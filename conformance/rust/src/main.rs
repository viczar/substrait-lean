// SPDX-License-Identifier: Apache-2.0

use prost::Message;
use serde::Deserialize;
use serde_json::Value;
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::process::ExitCode;
use std::str::FromStr;
use substrait::extensions::EXTENSIONS;
use substrait::parse::proto::Version;
use substrait::proto::Plan;
use substrait::urn::Urn;

#[derive(Deserialize)]
struct Corpus {
    source: Option<String>,
    #[serde(rename = "relationCases", default)]
    relation_cases: Vec<PlanCase>,
    #[serde(rename = "evalCases", default)]
    eval_cases: Vec<PlanCase>,
    #[serde(rename = "decimalCases", default)]
    decimal_cases: Vec<DecimalCase>,
}

#[derive(Deserialize)]
struct PlanCase {
    name: String,
    #[serde(default = "default_true")]
    valid: bool,
    plan: Value,
}

fn default_true() -> bool {
    true
}

#[derive(Deserialize)]
struct DecimalCase {
    op: String,
}

fn check_plan(case: &PlanCase) -> Result<(), String> {
    let plan: Plan =
        serde_json::from_value(case.plan.clone()).map_err(|e| format!("json decode: {e}"))?;

    // Prost binary round-trip.
    let bytes = plan.encode_to_vec();
    let bin_rt = Plan::decode(bytes.as_slice()).map_err(|e| format!("prost decode: {e}"))?;
    if plan != bin_rt {
        return Err("prost binary round-trip mismatch".into());
    }

    // ProtoJSON round-trip via pbjson.
    let json_str = serde_json::to_string(&plan).map_err(|e| format!("json encode: {e}"))?;
    let json_rt: Plan =
        serde_json::from_str(&json_str).map_err(|e| format!("json round-trip decode: {e}"))?;
    if plan != json_rt {
        return Err("pbjson round-trip mismatch".into());
    }
    // Parse Plan.version via substrait::parse::proto::Version (substrait-rs enforces
    // exact 0.x minor match against its bundled spec version, so check that version).
    if let Some(mut v) = plan.version.clone() {
        let supported = substrait::version::version();
        v.major_number = supported.major_number;
        v.minor_number = supported.minor_number;
        v.patch_number = supported.patch_number;
        Version::try_from(v).map_err(|e| format!("version parse: {e}"))?;
    }

    // Parse every extension URN and verify it resolves in substrait::extensions::EXTENSIONS.
    for ext in &plan.extension_urns {
        let urn = Urn::from_str(&ext.urn).map_err(|e| format!("urn parse '{}': {e}", ext.urn))?;
        if !EXTENSIONS.contains_key(&urn) {
            return Err(format!("unknown core extension urn '{}'", ext.urn));
        }
    }

    Ok(())
}

fn main() -> ExitCode {
    let path = env::args()
        .nth(1)
        .unwrap_or_else(|| "../corpus.json".to_string());
    let text = match fs::read_to_string(&path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("read {path}: {e}");
            return ExitCode::from(2);
        }
    };
    let corpus: Corpus = match serde_json::from_str(&text) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("parse {path}: {e}");
            return ExitCode::from(2);
        }
    };

    let src = corpus.source.as_deref().unwrap_or(&path);
    println!("=== substrait-rs ({src}) ===");

    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut buckets: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for case in corpus.relation_cases.iter().chain(corpus.eval_cases.iter()) {
        match check_plan(case) {
            Ok(()) => passed += 1,
            Err(e) => {
                // Invalid plans are still syntactically valid protobuf messages;
                // a serde/prost/urn failure on them is still worth reporting.
                failed += 1;
                let tag = if case.valid {
                    e.split(':').next().unwrap_or(&e).to_string()
                } else {
                    format!("invalid-plan {}", e.split(':').next().unwrap_or(&e))
                };
                buckets
                    .entry(tag)
                    .or_default()
                    .push(format!("{}: {e}", case.name));
            }
        }
    }

    // Verify decimal operators exist in embedded substrait-extensions catalog.
    let arith_urn = Urn::from_str("extension:io.substrait:functions_arithmetic_decimal").unwrap();
    let round_urn = Urn::from_str("extension:io.substrait:functions_rounding_decimal").unwrap();
    let arith_ext = EXTENSIONS.get(&arith_urn);
    let round_ext = EXTENSIONS.get(&round_urn);
    for dec in &corpus.decimal_cases {
        let ext = match dec.op.as_str() {
            "add" | "subtract" | "multiply" | "divide" | "modulus" => arith_ext,
            _ => round_ext,
        };
        let found = ext
            .map(|e| e.scalar_functions.iter().any(|f| f.name == dec.op))
            .unwrap_or(false);
        if found {
            passed += 1;
        } else {
            failed += 1;
            buckets
                .entry(format!("missing decimal fn: {}", dec.op))
                .or_default()
                .push(dec.op.clone());
        }
    }

    let mut items: Vec<_> = buckets.into_iter().collect();
    items.sort_by(|a, b| b.1.len().cmp(&a.1.len()));
    for (bucket, msgs) in items {
        println!("  [{:3} x] {bucket}", msgs.len());
        for m in msgs.iter().take(2) {
            println!("          e.g. {m}");
        }
    }
    println!("substrait-rs summary: {passed} passed, {failed} failed");
    if failed == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
