-- SPDX-License-Identifier: Apache-2.0
import Substrait.Types
import Substrait.Decimal
import Substrait.Rel

/-!
# Integer rounding, `Cast` nullability, and IEEE 754 floats in relations

Models three further edge cases in the specification:

1. **Integer `round(x: iN, s: i32) -> iN?`** (`extensions/functions_rounding.yaml`):
   unlike decimal `round`, integer `round` keeps the same width `iN` and
   declares no `overflow` option.
2. **`Cast` with `FAILURE_BEHAVIOR_RETURN_NULL`** (`proto/substrait/algebra.proto`,
   `site/docs/expressions/specialized_record_expressions.md`): neither the
   proto nor the docs require `Cast.type` to be nullable when
   `FAILURE_BEHAVIOR_RETURN_NULL` is selected.
3. **IEEE 754 `fp32` / `fp64` (`NaN`, `-0.0`, `+0.0`)** in `SortRel` and
   `SetRel` (`site/docs/types/type_classes.md`, `extensions/functions_comparison.yaml`,
   `site/docs/relations/logical_relations.md`).
-/

namespace Substrait.Floats

open Substrait.Decimal

/-! ## Integer `round` (`extensions/functions_rounding.yaml`) -/

/-- `round(x: iN, s: i32)` using the rounding modes of `functions_rounding.yaml`:
for `s ≥ 0` the integer is unchanged; for `s < 0` it rounds to a multiple of
`10^(-s)`. -/
def intRound (mode : RoundingMode) (x : Int) (s : Int) : Int :=
  roundDecimal mode ⟨1, 0⟩ x s

/-! ## `Cast` (`proto/substrait/algebra.proto:1518`) -/

inductive CastFailureBehavior where
  | returnNull
  | throwException
  deriving DecidableEq, Repr

/-- Execute a `Cast` given a partial conversion `convert : Value → Option Value`
(returning `none` on conversion failure). -/
def evalCast (convert : Value → Option Value) (fb : CastFailureBehavior) (v : Value) : Option Value :=
  match v with
  | .null => some .null
  | _ =>
      match convert v with
      | some w => some w
      | none =>
          match fb with
          | .returnNull => some .null
          | .throwException => none

/-- Soundness of `Cast` into target type `target`. -/
def CastSound (src target : Ty) (convert : Value → Option Value) (fb : CastFailureBehavior) : Prop :=
  ∀ v w, Value.check v src = true → evalCast convert fb v = some w → Value.check w target = true

/-! ## IEEE 754 floating-point values (`NaN`, `-0.0`, `+0.0`, `±∞`) -/

/-- Abstract IEEE 754 floating-point values preserving the ordering and equality
anomalies of `NaN`, `-0.0`, `+0.0`, and `±∞`. -/
inductive Fp where
  | negInf
  | finite (n : Int) -- non-zero finite values (scaled; zero is split into `negZero`/`posZero`)
  | negZero
  | posZero
  | posInf
  | nan
  deriving DecidableEq, Repr

/-- Numerical rank of non-NaN values (with `-0.0` and `+0.0` both at `0`). -/
def Fp.numVal : Fp → Int
  | .finite n => n
  | _ => 0

/-- IEEE 754 `x == y`: `NaN` equals nothing (not even itself); `-0.0 == +0.0`. -/
def fpEq : Fp → Fp → Bool
  | .nan, _ | _, .nan => false
  | .negInf, .negInf | .posInf, .posInf => true
  | .negZero, .negZero | .negZero, .posZero | .posZero, .negZero | .posZero, .posZero => true
  | .finite a, .finite b => decide (a = b)
  | _, _ => false

/-- IEEE 754 `x < y`: `NaN` is unordered with every value. -/
def fpLt : Fp → Fp → Bool
  | .nan, _ | _, .nan => false
  | .negInf, .negInf | .posInf, _ | _, .negInf => false
  | .negInf, _ | _, .posInf => true
  | a, b => decide (a.numVal < b.numVal)

/-- IEEE 754 `x <= y`: `NaN` is unordered with every value; `-0.0 <= +0.0` and
`+0.0 <= -0.0`. -/
def fpLe (a b : Fp) : Bool := fpLt a b || fpEq a b

/-- A total order on `Fp` placing `NaN` above `+∞` (as in PostgreSQL, DuckDB,
and Arrow), with `-0.0` ordered before `+0.0`. -/
def Fp.totalRank : Fp → Nat
  | .negInf => 0
  | .finite _ => 1
  | .negZero => 2
  | .posZero => 3
  | .posInf => 4
  | .nan => 5

def fpTotalLe (a b : Fp) : Bool :=
  match a, b with
  | .finite x, .finite y => decide (x ≤ y)
  | .finite x, .negZero | .finite x, .posZero => decide (x ≤ 0)
  | .negZero, .finite y | .posZero, .finite y => decide (0 ≤ y)
  | a, b => decide (a.totalRank ≤ b.totalRank)

/-- `dedup`, `intersection`, and `minus` parameterized by a custom equality
predicate (to compare IEEE `fpEq` with structural equality). -/
def memBy (eq : Fp → Fp → Bool) (x : Fp) (l : List Fp) : Bool := l.any (eq x)

def dedupByFrom (eq : Fp → Fp → Bool) (seen : List Fp) : List Fp → List Fp
  | [] => []
  | x :: xs =>
      if memBy eq x seen then dedupByFrom eq seen xs else x :: dedupByFrom eq (x :: seen) xs

def dedupBy (eq : Fp → Fp → Bool) (l : List Fp) : List Fp := dedupByFrom eq [] l

def interBy (eq : Fp → Fp → Bool) (p s : List Fp) : List Fp :=
  dedupBy eq (p.filter fun x => memBy eq x s)

def minusBy (eq : Fp → Fp → Bool) (p s : List Fp) : List Fp :=
  dedupBy eq (p.filter fun x => !memBy eq x s)

end Substrait.Floats
