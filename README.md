# Lean model of Substrait

An executable [Lean 4](https://lean-lang.org) model of a core of the
[Substrait](https://substrait.io) specification, and a machine-checked proof
suite against it. The model is not normative: where it and the specification
disagree, the specification wins and the model is a bug. Its purpose is to
make the documented semantics precise enough to check for internal
consistency.

## Specification version

The model follows Substrait `main` at commit
[`9143f2a`](https://github.com/substrait-io/substrait/commit/9143f2a), one
grammar-only commit after release
[0.109.0](https://github.com/substrait-io/substrait/releases/tag/v0.109.0).
File paths in the docstrings, such as `site/docs/relations/logical_relations.md`,
are relative to the [specification repository](https://github.com/substrait-io/substrait).

## Building

Install [elan](https://github.com/leanprover/elan); `lean-toolchain` pins the
Lean version. The model has no dependencies beyond Lean core.

```bash
lake build
```

`lake build` type-checks the model and every proof. A failing proof, a
spec example that no longer evaluates to its documented result, or a theorem
that relies on `sorry` or `native_decide` fails the build.

## Layout

| Module | Contents |
| --- | --- |
| `Substrait/Types.lean` | Type classes with outermost nullability, values, `Value.check` (membership incl. ranges of `i8`..`i64`, `date`, `DECIMAL<P,S>`, `VARCHAR<L>`) |
| `Substrait/Expr.lean` | Literals, field references, Kleene `and`/`or`/`not`, `equal`, `lt`, `is_null`; type derivation (`MIRROR` / `DECLARED_OUTPUT`) and evaluation |
| `Substrait/Rel.lean` | `ReadRel` (virtual table + filter), `FilterRel`, `ProjectRel`, `CrossRel`, `JoinRel` (all 12 join types, post-join filter), `SetRel` (all 8 operations), `FetchRel`, `SortRel`, `AggregateRel` (grouping sets, `count`/`count(*)`/`sum`/`min`/`max`), `ConsistentPartitionWindowRel` (`ROWS`/`RANGE` frames; `row_number`, `rank`, `dense_rank`, `first_value`, `last_value`, and the aggregates over a frame), `RelCommon.emit`; `Rel.schema` and `Rel.eval` |
| `Substrait/Decimal.lean` | Decimal arithmetic (`add`, `subtract`, `multiply`, `divide`, `modulus`, `bitwise_*`) and rounding (`ceil`, `floor`, `round`) type derivations and runtime semantics |
| `Substrait/Extensions.lean` | Extension nullability modes (`MIRROR`, `DECLARED_OUTPUT`, `DISCRETE`), `VARCHAR<L>` length-changing functions, and `date` / `precision_timestamp<P>` range embedding |
| `Substrait/Decomposable.lean` | `decomposable: MANY` aggregate phase model, signed/unsigned `overflow` modes (`SILENT`, `SATURATE`, `ERROR`), and `any_value` |
| `Substrait/Floats.lean` | Integer `round`, `Cast` failure behavior (`RETURN_NULL` vs `THROW_EXCEPTION`), and IEEE 754 `NaN`/`-0.0` ordering and equality |
| `SubstraitProofs/Examples.lean` | Examples transcribed from the docs, checked by the kernel with `decide` |
| `SubstraitProofs/ExprSound.lean` | Expression type soundness |
| `SubstraitProofs/Soundness.lean` | Relation schema soundness |
| `SubstraitProofs/SetOps.lean` | Set-operation multiplicities |
| `SubstraitProofs/Sort.lean` | Sort correctness |
| `SubstraitProofs/Window.lean` | Window frame semantics |
| `SubstraitProofs/Joins.lean` | Join properties |
| `SubstraitProofs/Laws.lean` | Rewrite laws |
| `SubstraitProofs/Decimal.lean` | Decimal type well-formedness, exactness, overflow bounds, and counterexamples against `functions_arithmetic_decimal.yaml` and `functions_rounding_decimal.yaml` |
| `SubstraitProofs/Extensions.lean` | Extension nullability unsoundness proofs, `VARCHAR<L>` length violations, and exact `date` → `precision_timestamp<P>` threshold |
| `SubstraitProofs/Decomposable.lean` | Pigeonhole impossibility proofs for signed `SATURATE`/`ERROR` `sum` and `avg`, sequential order/partition-dependence counterexamples, and positive decomposability proofs for wrapping signed `sum`, unsigned `sum`/`count`, and `any_value` |
| `SubstraitProofs/Floats.lean` | Integer `round` overflow witnesses across `i8`..`i64`, `Cast` `RETURN_NULL` unsoundness, and IEEE 754 `NaN`/`-0.0` breakdown in `SortRel` and `SetRel` |
| `SubstraitProofs/Axioms.lean` | Fails if any theorem uses an axiom beyond `propext`, `Classical.choice`, `Quot.sound` |
| `ExportCorpus.lean` | Exports ProtoJSON relation plans (`Rel.schema`), virtual-table execution plans (`Rel.eval`), decimal type-derivation vectors (`Substrait.Decimal`), and a seeded plan fuzzer |

## What is proven

| Theorem | Statement |
| --- | --- |
| `Rel.eval_sound` | If `r.schema = some s` and `r.eval = some rows`, every record conforms to `s`: right width, right types, values in range, and `null` only in nullable fields. This covers the documented output nullability of every join type, set operation, grouping set, window function, and emit. |
| `Expr.eval_sound` | A well-typed expression never fails and yields a value of its derived type. |
| `count_unionAll`, `count_minusPrimaryAll`, `count_intersectionMultisetAll`, … | One theorem per row of the "Set Operation Types" table: `m + Σnᵢ`, `max(0, m − Σnᵢ)`, `min(m, n₁, …)`, and the distinct variants. |
| `sort_eval` | `SortRel` returns a permutation of its input, ordered by the sort fields (direction and null placement). |
| `semi_anti_partition`, `left_join_preserves`, `leftSingle_length`, `leftMark_length`, `inner_join_length`, `markValue_spec` | Join behaviour from the "Join Types" table. |
| `inner_join_eq_filter_cross`, `inner_join_true_eq_cross` | An inner join is a filter over the cross product; on `true` it is the cross product. |
| `postJoinFilter_eq_filter` | The post-join filter equals a `FilterRel` above the join. |
| `filter_fusion`, `filter_comm`, `filter_cross_pushdown` | Filter fusion, commutation, and pushdown below a cross product, for valid plans. |
| `fetch_fusion`, `cross_assoc`, `unionAll_assoc`, `unionAll_comm` | Further rewrite laws. |
| `windowRows_input` | A window relation returns each input record once, in input order, followed by one value per window function. |
| `frame_within_partition`, `frame_unbounded` | A frame never crosses a partition boundary; `Unbounded` to `Unbounded` is the whole partition in either mode. |
| `rows_frame_eq_slice`, `rows_frame_empty`, `rows_frame_past_end`, `rows_currentRow_frame` | `ROWS` bounds are row positions intersected with the partition, without clamping: a lower bound after the upper bound, or past the last record, frames nothing; `CurrentRow` is the current record only, even with peers. |
| `range_frame_peer`, `range_frame_perm`, `range_currentRow_frame` | `RANGE` frames are closed under peers, do not depend on the order of peers, and `CurrentRow` is the peer group. |
| `range_offset_interval`, `range_offset_excludes_null`, `range_null_current` | `RANGE` `Preceding(a)` through `Following(b)` frames the values in `[v − a, v + b]` (ascending) or `[v − b, v + a]` (descending); it never reaches `null` ordering values, and a `null` current value makes it `CurrentRow`. |
| `rows_zero_offset`, `range_zero_offset` | An offset that evaluates to zero is `CurrentRow` in both modes. |
| `rank_peer`, `denseRank_le_rank` | Peers share `rank` and `dense_rank`; `dense_rank ≤ rank`. |
| `addTy_wf`, `mulTy_wf`, `divTy_wf`, `modTy_wf`, `ceilTy_wf`, `roundTy_wf`, `bitwiseTy_wf` | Every extension decimal formula preserves `1 ≤ P ≤ 38 ∧ 0 ≤ S ≤ P`; `divDocTy_not_wf` shows the `scalar_functions.md` division example does not (substrait-io/substrait#1216). |
| `add_exact_sound`, `sub_exact_sound`, `add_zero_overflows` | `add`/`subtract` are exact when `init_prec ≤ 38`, but above 38 `min_scale = 6` steals integer digits so adding `0` can overflow. |
| `mul_exact_fits_sum`, `mul_unnecessary_scale_loss` | `P1 + P2` digits always suffice; the `+ 1` in `P1 + P2 + 1` is redundant and drops a scale digit at `19 + 19 = 38`. |
| `divTy_int_digits`, `div_by_one_overflows` | `divide` preserves integer digits up to `P1 - S1 + S2 ≤ 32`, but `x / 1` overflows for `DECIMAL<33, 0> / DECIMAL<1, 0>`. |
| `modTy_initPrec_le_38`, `modTy_no_borrow`, `mod_trunc_sound`, `mod_floor_unsound` | `modulus` never reaches `init_prec > 38` (borrowing branch is dead code), never overflows under `TRUNCATE`, and overflows `DECIMAL<1, 1>` under `FLOOR` (`-0.1 mod 9 = 8.9`). |
| `ceil_sound`, `floor_sound` | `ceil` and `floor` never overflow `DECIMAL<min(P - S + 1, 38), 0>`, even at `P = 38`. |
| `round_nearest_sound_lt_38`, `round_ceiling_unsound`, `round_nearest_overflows_38` | `round` is sound under nearest/truncate rounding when `P < 38`, overflows at `P = 38` (no `overflow` option), and overflows even at `P = 1` under directional rounding with negative `s`. |
| `bitwise_and_nonneg_sound`, `bitwise_or_unsound`, `bitwise_xor_unsound`, `bitwise_and_signed_unsound` | Non-negative `bitwise_and` is sound; `8 \| 7 = 15`, `8 ^ 7 = 15`, and two's-complement `-9 & -8 = -16` all overflow `DECIMAL<max(P1, P2), 0>` (including at `P = 38`), with no `overflow` option. |
| `mirror_scalar_unsound_of_null`, `mirror_agg_unsound_of_empty_null`, `declaredOutput_nonnull_unsound_of_empty_null` | `MIRROR` is unsound for any function with a `NULL`-producing option (substrait-io/substrait#990) or any aggregate returning `null` on empty input (`string_agg`); non-nullable `DECLARED_OUTPUT` is unsound for `first_value`/`last_value` (substrait-io/substrait#1336). |
| `varcharSubstring_sound`, `varcharConcat_unsound`, `varcharRepeat_unsound`, `varcharLpad_unsound` | `substring` preserves `VARCHAR<L1>`; `concat`, `repeat`, and `lpad` violate it. |
| `date_embeds_timestamp_iff`, `date_overflow_witnesses` | Every valid `date` fits in `precision_timestamp<P>` iff `P ≤ 7`; `9999-12-31` overflows `P = 8`, `1000-01-01` overflows `P = 9`, and `2026-01-01` overflows `P = 12`. |
| `exactClampSum_not_decomposable`, `exactErrSum_not_decomposable`, `exactAvgSign_not_decomposable` | By pigeonhole, no finite intermediate type `Fin N` (`i64`, `i64?`, `DECIMAL?<38,S>`, `STRUCT<i64,i64>`) can decompose exact-clamped `sum`, exact-checked `sum`, or exact `avg`. |
| `satAdd64_not_assoc`, `satFold_not_perm_invariant`, `errFold_not_perm_invariant`, `errFold_not_decomposable`, `satMul64_not_assoc`, `errProd_not_decomposable`, `avg_i64_intermediate_overflows` | Step-by-step `SATURATE`/`ERROR` folding breaks multiset invariance (`ordered: false`) and `decomposable: MANY` for `sum` and `product`; `avg([i64Max, i64Max])` overflows `STRUCT<i64,i64>` on 2 rows. |
| `wrapSum64_decomp`, `wrapSum64_perm`, `natSatSum_decomp`, `natErrSum_decomp`, `anyValue_decomposable` | Positive classification: wrapping signed `sum`, non-negative `sum`/`count` under all three overflow modes, and `any_value` via `any1?` **are** decomposable. |
| `intRound_overflows_all_widths`, `intRound_truncate_sound` | Integer `round(x, -1)` overflows every width `i8`..`i64` at both ends under nearest and directional rounding (no `overflow` option); only `TRUNCATE` is overflow-free. |
| `cast_returnNull_unsound_of_required` | `Cast` with `FAILURE_BEHAVIOR_RETURN_NULL` is unsound whenever `Cast.type` is non-nullable and conversion can fail. |
| `fpLe_not_total`, `fpLe_not_antisymm`, `insertionSort_fpLe_unsorted`, `insertionSort_notFpLt_corrupts_finites`, `fpEq_breaks_setops`, `insertionSort_fpTotalLe_sorted` | IEEE `NaN` breaks `SortRel` (even misordering finite values under `¬(y < x)`) and `SetRel`; `-0.0`/`+0.0` breaks antisymmetry; placing `NaN` above `+∞` restores `Sorted`. |

## Modeling decisions

The specification leaves these open; the model picks one reading.

- **`MINUS (Multiset)`** keeps the primary input's multiplicity of every
  record that is missing from at least one secondary input.
- **Empty grouping set on empty input** yields one record (as SQL does for
  `SELECT count(*) FROM empty`).
- **Anti joins** keep a left record when no partner makes the condition
  `true`, including when the condition is `null` for every partner. This is
  the documented "no join partner" rule, not SQL `NOT IN`.
- **`equal` on nested values** is structural equality once neither side is
  `null` at the top level; set operations compare whole records the same
  way, so `NULL` matches `NULL`.
- **Sorting** is stable.
- **Fetch** offset and count are constants; `count = none` returns every
  remaining record.
- **Virtual tables** hold literal records rather than expressions.
- **Window output order** is input order. Partitions are sorted stably,
  so peers keep their input order, and every function of one
  `ConsistentPartitionWindowRel` sees the same tie order (substrait-io/substrait#1267).
- **Ranking functions** (`row_number`, `rank`, `dense_rank`) ignore the
  frame and see the whole partition, as in SQL (substrait-io/substrait#1264).
- **`first_value` / `last_value`** return `null` on an empty frame, so the
  model types the result as nullable. `functions_arithmetic.yaml` declares a
  non-nullable `any1`, which an empty frame contradicts (substrait-io/substrait#1336).
- **Frame boundaries are exact.** `ROWS` positions and `RANGE` boundary
  values `v ± d` are computed without overflow or clamping
  (substrait-io/substrait#1321, substrait-io/substrait#1323).
- **`RANGE` offset types.** The ordering expression must be `i8`..`i64` and
  the offset of the same type, the only modeled pairs with
  `add(T, D) -> T` and `subtract(T, D) -> T`.
- **`RANGE` offsets and nulls.** A `null` ordering value sorts outside every
  finite boundary, so an offset bound around a non-null value never reaches it.
  A `null` current value makes an offset `CurrentRow` without evaluating the
  offset, so a `null` or negative offset is no error there (substrait-io/substrait#1266).
- **Offsets** are `offset_expr`, evaluated on the current record; `null` or
  negative is a runtime error. Only a literal zero counts as statically
  known and is rejected.
- **`sum`** uses `overflow: ERROR`; an overflow is a runtime error.

## Not modeled

Full IEEE 754 arithmetic, full string/temporal/interval extension libraries, maps, lambdas,
user-defined types, the `unbound` type, subqueries and
outer references, `LateralJoinRel`, `ReferenceRel` and plan DAGs, write/DDL
relations, physical relations other than `ConsistentPartitionWindowRel`,
window functions inside `ProjectRel`, `percent_rank`, `cume_dist`, `ntile`,
`nth_value`, `lead`, `lag`, window function options (`ignore_nulls`), the
deprecated integer `offset`, decimal and temporal `RANGE` offsets,
`best_effort_filter`, read projections, clustered and custom sort directions,
and distribution/orderedness properties.

## Differential conformance testing

`ExportCorpus.lean` exports standard Substrait ProtoJSON plans graded by the
proven-sound `Rel.schema` and `Rel.eval` functions so external libraries and
query engines can be tested without touching Lean:

```bash
# Deterministic corpus (relation schemas, decimal type derivations, and VirtualTable eval cases)
lake exe export-corpus > conformance/corpus.json

# Randomized nested plan + decimal fuzzer (valid and negative cases)
lake exe export-corpus --fuzz 500 --seed 42 > conformance/fuzz.json
```

Runners under `conformance/`:

| Runner | Target | Checks |
| --- | --- | --- |
| `conformance/go` | `substrait-go` | `PlanFromProto`, `RecordType()`, decimal `ResolveType` |
| `conformance/run_python.py` | `substrait-python` | `infer_plan_schema`, `derivation_expression.evaluate` |
| `conformance/java` | `substrait-java` (`io.substrait:core`) | `ProtoPlanConverter`, `getRecordType()`, `ScalarFunctionVariant.resolveType` |
| `conformance/rust` | `substrait-rs` | `pbjson` + Prost round-trip, `Version`, `Urn`, `EXTENSIONS` catalog |
| `conformance/run_eval_datafusion.py` | Apache DataFusion (`datafusion-substrait`) | End-to-end `VirtualTable` execution diff against `Rel.eval` |
