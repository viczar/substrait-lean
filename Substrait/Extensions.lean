-- SPDX-License-Identifier: Apache-2.0
import Substrait.Types

/-!
# Extension nullability, `VARCHAR` bounds, and temporal ranges

Models three cross-cutting extension contracts from the specification:

1. **Nullability handling** (`site/docs/expressions/scalar_functions.md`):
   `MIRROR`, `DECLARED_OUTPUT`, and `DISCRETE` output-nullability derivation.
2. **`VARCHAR<L>` length-changing string functions**
   (`extensions/functions_string.yaml`): `substring`, `concat`, `repeat`,
   `lpad`.
3. **Temporal precision ranges** (`site/docs/types/type_classes.md`,
   `extensions/functions_datetime.yaml`): embedding `date` (`1000-01-01` to
   `9999-12-31`) into `precision_timestamp<P>` (`int64` units of `10^(-P)` s
   since `1970-01-01`).
-/

namespace Substrait.Extensions

/-! ## Nullability handling -/

/-- `site/docs/expressions/scalar_functions.md`, "Nullability Handling". -/
inductive NullabilityMode where
  | mirror
  | declaredOutput
  | discrete
  deriving DecidableEq, Repr

/-- Outermost nullability of a function's derived return type. -/
def deriveNullability (mode : NullabilityMode) (argNulls : List Bool) (declared : Bool) : Bool :=
  match mode with
  | .mirror => argNulls.any id
  | .declaredOutput | .discrete => declared

/-- A scalar function implementation `impl` is nullability-sound for
`(mode, declared)` if, whenever every argument conforms to its type, any
returned value conforms to the derived output nullability. -/
def ScalarNullSound (mode : NullabilityMode) (declared : Bool) (retBase : Ty)
    (impl : List Value → Option Value) : Prop :=
  ∀ (argTys : List Ty) (args : List Value) (res : Value),
    Value.checkRow args argTys = true →
    impl args = some res →
    Value.check res (retBase.withNullable (deriveNullability mode (argTys.map Ty.nullable) declared)) = true

/-- An aggregate function implementation `impl` is nullability-sound for
`(mode, declared)` if, for every group of conforming records (including the
empty group), any returned value conforms to the derived output nullability. -/
def AggNullSound (mode : NullabilityMode) (declared : Bool) (retBase : Ty)
    (impl : List (List Value) → Option Value) : Prop :=
  ∀ (argTys : List Ty) (group : List (List Value)) (res : Value),
    (∀ row ∈ group, Value.checkRow row argTys = true) →
    impl group = some res →
    Value.check res (retBase.withNullable (deriveNullability mode (argTys.map Ty.nullable) declared)) = true

/-! ## `VARCHAR<L>` operations -/

/-- `substring(s, start, len)` with 1-based `start` (simplified positive case). -/
def varcharSubstring (s : String) (start len : Nat) : String :=
  String.ofList ((s.toList.drop (start - 1)).take len)

/-- `concat(a, b)` on two `VARCHAR<L1>` values. -/
def varcharConcat (a b : String) : String := a ++ b

/-- `repeat(s, n)` on `VARCHAR<L1>` and `i64`. -/
def varcharRepeat (s : String) : Nat → String
  | 0 => ""
  | n + 1 => s ++ varcharRepeat s n

/-- `lpad(s, targetLen, pad)` on `VARCHAR<L1>`, `i32`, `VARCHAR<L2>`
(simplified single-char pad when `s.length < targetLen`). -/
def varcharLpad (s : String) (targetLen : Nat) (pad : Char) : String :=
  String.ofList (List.replicate (targetLen - s.length) pad) ++ s

/-! ## Temporal ranges (`date` vs `precision_timestamp<P>`) -/

/-- `PRECISION_TIMESTAMP<P>`: `0 ≤ P ≤ 12`, stored as an `int64` count of
`10^(-P)`-second units since `1970-01-01 00:00:00`. -/
def precisionTimestampWf (p : Nat) : Bool := p ≤ 12

def precisionTimestampAdmits (p : Nat) (t : Int) : Bool := p ≤ 12 && Int.inBits 64 t

/-- Midnight of a `date` (days since `1970-01-01`) expressed in `10^(-P)` s
units (`add(date, interval_day<P>)` at 0 offset, or `assume_timezone(date, tz, P)`
in UTC). -/
def dateToTimestamp (p : Nat) (days : Int) : Int := days * 86400 * (10 ^ p : Nat)

/-- `2026-01-01`, in days since `1970-01-01`. -/
def date2026Jan1 : Int := 20454

end Substrait.Extensions
