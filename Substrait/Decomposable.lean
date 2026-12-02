-- SPDX-License-Identifier: Apache-2.0
import Substrait.Types

/-!
# Aggregate decomposability and overflow

Models Substrait's `decomposable: MANY` aggregate execution phases
(`INITIAL_TO_INTERMEDIATE`, `INTERMEDIATE_TO_INTERMEDIATE`,
`INTERMEDIATE_TO_RESULT`, `INITIAL_TO_RESULT`,
`site/docs/expressions/aggregate_functions.md`, `proto/substrait/algebra.proto`)
and the three `overflow` modes (`SILENT`, `SATURATE`, `ERROR`) declared on
`sum`, `sum0`, `avg`, `product`, and `count` across
`extensions/functions_arithmetic.yaml`,
`extensions/functions_arithmetic_decimal.yaml`,
`extensions/functions_aggregate_generic.yaml`, and
`extensions/unsigned_integers.yaml`.
-/

namespace Substrait.Decomposable

/-- A decomposition of an aggregate `List α → β` through an intermediate state
type `γ`: `init` (`INITIAL_TO_INTERMEDIATE`), `merge`
(`INTERMEDIATE_TO_INTERMEDIATE`), and `fin` (`INTERMEDIATE_TO_RESULT`). -/
structure Decomp (α β γ : Type) where
  init : List α → γ
  merge : γ → γ → γ
  fin : γ → β

/-- `D` faithfully decomposes `spec`: running `INITIAL_TO_INTERMEDIATE` then
`INTERMEDIATE_TO_RESULT` matches `INITIAL_TO_RESULT`, and merging any two
partitions matches aggregating their concatenation. -/
def Decomp.Implements {α β γ : Type} (D : Decomp α β γ) (spec : List α → β) : Prop :=
  (∀ xs, D.fin (D.init xs) = spec xs) ∧
  (∀ xs ys, D.fin (D.merge (D.init xs) (D.init ys)) = spec (xs ++ ys))

/-! ## Signed integer overflow operations (`i64`) -/

def i64Min : Int := -9223372036854775808

/-- Clamp `x` into `[lo, hi]`. -/
def clamp (lo hi x : Int) : Int := max lo (min hi x)

/-- Exact signed sum, clamped to `[-M, M]` at the end (`overflow: SATURATE`,
global reading). -/
def exactClampSum (M : Int) (xs : List Int) : Int := clamp (-M) M xs.sum

/-- Exact signed sum, erroring iff outside `[-M, M]` (`overflow: ERROR`,
global reading). -/
def exactErrSum (M : Int) (xs : List Int) : Option Int :=
  if -M ≤ xs.sum ∧ xs.sum ≤ M then some xs.sum else none

/-- Sign of the exact mathematical average (`-1`, `0`, `1`), or `none` on empty. -/
def exactAvgSign (xs : List Int) : Option Int :=
  if xs.isEmpty then none
  else some (if 0 < xs.sum then 1 else if xs.sum < 0 then -1 else 0)

/-- Step-by-step saturating `i64` addition and multiplication. -/
def satAdd64 (a b : Int) : Int := clamp i64Min i64Max (a + b)
def satMul64 (a b : Int) : Int := clamp i64Min i64Max (a * b)

/-- Step-by-step error-on-overflow `i64` addition and multiplication. -/
def errAdd64 (a b : Int) : Option Int :=
  if Int.inBits 64 (a + b) then some (a + b) else none

def errMul64 (a b : Int) : Option Int :=
  if Int.inBits 64 (a * b) then some (a * b) else none

/-- Left-fold saturating sum (`overflow: SATURATE`, sequential reading). -/
def satFoldSum (xs : List Int) : Int := xs.foldl satAdd64 0

/-- Left-fold checked sum (`overflow: ERROR`, sequential reading). -/
def errFoldSum (xs : List Int) : Option Int := xs.foldlM errAdd64 0

/-- Left-fold checked product (`overflow: ERROR`, sequential reading). -/
def errFoldProd (xs : List Int) : Option Int := xs.foldlM errMul64 1

/-! ## Wrapping signed sum (`overflow: SILENT`, `BitVec 64`) -/

def wrapSum64 (xs : List Int) : BitVec 64 :=
  xs.foldl (fun acc x => acc + BitVec.ofInt 64 x) 0

/-! ## Non-negative (unsigned `sum` / `count`) sums -/

/-- Saturating sum on `Nat` (`unsigned_integers.yaml:sum`, `count`). -/
def natSatSum (M : Nat) (xs : List Nat) : Nat := min xs.sum M

def natSatAdd (M a b : Nat) : Nat := min (a + b) M

/-- Checked sum on `Nat` (`overflow: ERROR`). -/
def natErrSum (M : Nat) (xs : List Nat) : Option Nat :=
  if xs.sum ≤ M then some xs.sum else none

def natErrAdd (M : Nat) : Option Nat → Option Nat → Option Nat
  | some a, some b => if a + b ≤ M then some (a + b) else none
  | _, _ => none

/-! ## `any_value` (`functions_aggregate_generic.yaml`) -/

/-- `any_value` intermediate state (`any1?`): picks the first non-null value,
or `none` if the partition is empty or all-null. -/
def anyValueInit {α : Type} : List (Option α) → Option α
  | [] => none
  | some v :: _ => some v
  | none :: rest => anyValueInit rest

/-- `INTERMEDIATE_TO_INTERMEDIATE` merge for `any_value`: keeps a non-null
candidate whenever either partition produced one. -/
def anyValueMerge {α : Type} : Option α → Option α → Option α
  | some v, _ => some v
  | none, b => b

end Substrait.Decomposable
