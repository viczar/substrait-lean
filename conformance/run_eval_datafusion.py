#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Execute substrait-lean `evalCases` through Apache DataFusion's Rust Substrait consumer
and diff actual output rows (bag or ordered) against Lean's proven-sound `Rel.eval`."""

from __future__ import annotations

import json
import pathlib
import sys
from collections import Counter

from datafusion import SessionContext
from datafusion.substrait import Consumer, Serde
from google.protobuf import json_format
from substrait import plan_pb2


def row_key(row: list) -> tuple:
    return tuple((type(v).__name__, v) for v in row)


def normalize_val(v):
    if v is None:
        return None
    if isinstance(v, bool):
        return bool(v)
    if isinstance(v, int):
        return int(v)
    if isinstance(v, str):
        return str(v)
    return v


def run_eval_case(ctx: SessionContext, plan_dict: dict) -> list[list]:
    pb = json_format.ParseDict(plan_dict, plan_pb2.Plan())
    df_plan = Serde.deserialize_bytes(pb.SerializeToString())
    logical = Consumer.from_substrait_plan(ctx, df_plan)
    df = ctx.create_dataframe_from_logical_plan(logical)
    batches = df.collect()
    rows: list[list] = []
    for batch in batches:
        cols = [batch.column(i).to_pylist() for i in range(batch.num_columns)]
        for r in zip(*cols):
            rows.append([normalize_val(v) for v in r])
    return rows


def main() -> int:
    corpus_path = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).with_name("corpus.json")
    corpus = json.loads(corpus_path.read_text())
    cases = corpus.get("evalCases", [])
    if not cases:
        print(f"no evalCases in {corpus_path}")
        return 0

    print(f"=== datafusion-substrait eval ({corpus.get('source', corpus_path.name)}) ===")
    ctx = SessionContext()
    passed = 0
    failed = 0
    for c in cases:
        name = c["name"]
        ordered = c["ordered"]
        expected = [[normalize_val(v) for v in r] for r in c["expectedRows"]]
        try:
            actual = run_eval_case(ctx, c["plan"])
            ok = (actual == expected) if ordered else (Counter(map(row_key, actual)) == Counter(map(row_key, expected)))
            if ok:
                passed += 1
            else:
                failed += 1
                print(f"  MISMATCH {name} (ordered={ordered}):")
                print(f"    expected: {expected}")
                print(f"    actual:   {actual}")
        except Exception as e:
            failed += 1
            msg = str(e).splitlines()[0][:140]
            print(f"  ERROR    {name}: {type(e).__name__}: {msg}")
    print(f"datafusion-substrait eval summary: {passed} passed, {failed} failed")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
