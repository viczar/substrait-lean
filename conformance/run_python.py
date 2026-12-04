#!/usr/bin/env python3
"""Differential conformance runner: substrait-lean corpus -> substrait-python."""

import json
import pathlib
import sys
import yaml
from google.protobuf import json_format
from substrait import plan_pb2, type_pb2
from substrait.derivation_expression import evaluate as eval_type_expr
from substrait.type_inference import infer_plan_schema

ROOT = pathlib.Path(__file__).resolve().parent
CORPUS = ROOT / "corpus.json"
SPEC_EXT = ROOT.parent.parent / "substrait" / "extensions"


def ty_short(t: type_pb2.Type) -> str:
    kind = t.WhichOneof("kind")
    if not kind:
        return "unspecified"
    msg = getattr(t, kind)
    q = "?" if getattr(msg, "nullability", 0) == type_pb2.Type.NULLABILITY_NULLABLE else ""
    mapping = {
        "bool": "bool",
        "i8": "i8",
        "i16": "i16",
        "i32": "i32",
        "i64": "i64",
        "string": "string",
        "date": "date",
    }
    if kind in mapping:
        return mapping[kind] + q
    if kind == "decimal":
        return f"dec{q}<{msg.precision},{msg.scale}>"
    if kind == "varchar":
        return f"varchar{q}<{msg.length}>"
    return f"{kind}{q}"


def load_decimal_formulas() -> dict[str, str]:
    formulas: dict[str, str] = {}
    for fname in ("functions_arithmetic_decimal.yaml", "functions_rounding_decimal.yaml"):
        with open(SPEC_EXT / fname) as f:
            data = yaml.safe_load(f)
        for fn in data.get("scalar_functions", []):
            name = fn["name"]
            if name in ("add", "subtract", "multiply", "divide", "modulus", "ceil", "floor", "round"):
                formulas[name] = fn["impls"][0]["return"]
    return formulas


def main() -> int:
    corpus_path = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else CORPUS
    corpus = json.loads(corpus_path.read_text())
    passed = 0
    failed = 0
    buckets: dict[str, list[str]] = {}

    def record_fail(bucket: str, detail: str) -> None:
        nonlocal failed
        failed += 1
        buckets.setdefault(bucket, []).append(detail)

    print(f"=== substrait-python ({corpus.get('source', corpus_path.name)}) ===")
    for case in corpus["relationCases"]:
        name = case["name"]
        valid = case["valid"]
        expected = case["expectedSchema"]
        try:
            plan = json_format.ParseDict(case["plan"], plan_pb2.Plan())
            named = infer_plan_schema(plan)
            actual = [ty_short(t) for t in named.struct.types]
            if not valid:
                kind = name.split("invalid_")[-1] if "invalid_" in name else name
                record_fail(f"accepted_invalid:{kind}", f"{name}: expected INVALID, got {actual}")
            elif actual != expected:
                record_fail("schema_mismatch", f"{name}: expected {expected}, got {actual}")
            else:
                passed += 1
        except Exception as e:
            if not valid:
                passed += 1
            else:
                key = f"exception:{type(e).__name__}:{str(e)[:60]}"
                record_fail(key, f"{name}: {type(e).__name__}: {e}")

    formulas = load_decimal_formulas()
    for case in corpus["decimalCases"]:
        op = case["op"]
        expr = formulas[op]
        if "p1" in case:
            params = {"P1": case["p1"], "S1": case["s1"], "P2": case["p2"], "S2": case["s2"]}
            label = f"{op}({case['p1']},{case['s1']}; {case['p2']},{case['s2']})"
        else:
            params = {"P": case["p"], "S": case["s"]}
            label = f"{op}({case['p']},{case['s']})"
        try:
            out = eval_type_expr(expr, dict(params))
            actual = (out.decimal.precision, out.decimal.scale)
            expected = (case["expectedP"], case["expectedS"])
            if actual != expected:
                record_fail(f"decimal_mismatch:{op}", f"{label}: expected {expected}, got {actual}")
            else:
                passed += 1
        except Exception as e:
            record_fail(f"decimal_err:{op}:{type(e).__name__}", f"{label}: {e}")

    for bucket, items in sorted(buckets.items(), key=lambda kv: -len(kv[1])):
        print(f"  [{len(items):3d}x] {bucket}")
        for sample in items[:2]:
            print(f"        e.g. {sample}")
    print(f"substrait-python summary: {passed} passed, {failed} failed")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
