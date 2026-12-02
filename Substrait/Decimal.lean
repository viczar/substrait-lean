-- SPDX-License-Identifier: Apache-2.0
import Substrait.Types

/-!
# Decimal arithmetic and rounding

A model of the decimal type-derivation formulas and runtime operations in
`extensions/functions_arithmetic_decimal.yaml` and
`extensions/functions_rounding_decimal.yaml`, plus the worked division formula
in `site/docs/expressions/scalar_functions.md`.

Values are unscaled integers: an integer `v` at type `DECIMAL<p, s>` represents
`v / 10^s`, with `|v| < 10^p`, `1 ≤ p ≤ 38`, and `0 ≤ s ≤ p`. Bitwise
operations act on the 128-bit two's-complement representation documented in
`site/docs/types/type_classes.md`.
-/

namespace Substrait.Decimal

/-- Parameters `(P, S)` of a `DECIMAL<P, S>` type. -/
structure DecimalTy where
  p : Nat
  s : Nat
  deriving DecidableEq, Repr

/-- Well-formedness: `1 ≤ P ≤ 38` and `0 ≤ S ≤ P`. -/
def DecimalTy.wf (d : DecimalTy) : Bool := 1 ≤ d.p && d.p ≤ 38 && d.s ≤ d.p

/-- Value membership: unscaled integer `v` fits in `P` decimal digits. -/
def DecimalTy.admits (d : DecimalTy) (v : Int) : Bool := v.natAbs < 10 ^ d.p

/-! ## Type-derivation formulas -/

/-- The precision-capping and scale-borrowing tail shared by `add`, `subtract`,
`multiply`, `divide`, and `modulus` in `functions_arithmetic_decimal.yaml`.
Signed `Int` arithmetic matches the 64-bit signed integers of return-type
expressions (`scalar_functions.md`). -/
def borrow (initPrec initScale : Nat) : DecimalTy :=
  let minScale : Int := min (initScale : Int) 6
  let delta : Int := (initPrec : Int) - 38
  let prec : Nat := min initPrec 38
  let scaleAfterBorrow : Int := max ((initScale : Int) - delta) minScale
  let scale : Nat := if 38 < initPrec then scaleAfterBorrow.toNat else initScale
  ⟨prec, scale⟩

def addInitScale (d1 d2 : DecimalTy) : Nat := max d1.s d2.s

def addInitPrec (d1 d2 : DecimalTy) : Nat :=
  addInitScale d1 d2 + max (d1.p - d1.s) (d2.p - d2.s) + 1

/-- `add` and `subtract` in `functions_arithmetic_decimal.yaml`. -/
def addTy (d1 d2 : DecimalTy) : DecimalTy := borrow (addInitPrec d1 d2) (addInitScale d1 d2)

def subTy (d1 d2 : DecimalTy) : DecimalTy := addTy d1 d2

/-- `multiply` in `functions_arithmetic_decimal.yaml`. -/
def mulTy (d1 d2 : DecimalTy) : DecimalTy := borrow (d1.p + d2.p + 1) (d1.s + d2.s)

def divInitScale (d1 d2 : DecimalTy) : Nat := max 6 (d1.s + d2.p + 1)

def divInitPrec (d1 d2 : DecimalTy) : Nat := (d1.p - d1.s) + d2.p + divInitScale d1 d2

/-- `divide` in `functions_arithmetic_decimal.yaml`. -/
def divTy (d1 d2 : DecimalTy) : DecimalTy := borrow (divInitPrec d1 d2) (divInitScale d1 d2)

/-- The worked `Decimal Division` example in `scalar_functions.md` (no cap). -/
def divDocTy (d1 d2 : DecimalTy) : DecimalTy :=
  let s := max 6 (d1.s + d2.p + 1)
  ⟨(d1.p - d1.s) + d2.s + s, s⟩

def modInitScale (d1 d2 : DecimalTy) : Nat := max d1.s d2.s

def modInitPrec (d1 d2 : DecimalTy) : Nat :=
  min (d1.p - d1.s) (d2.p - d2.s) + modInitScale d1 d2

/-- `modulus` in `functions_arithmetic_decimal.yaml`. -/
def modTy (d1 d2 : DecimalTy) : DecimalTy := borrow (modInitPrec d1 d2) (modInitScale d1 d2)

/-- `bitwise_and`, `bitwise_or`, `bitwise_xor` in `functions_arithmetic_decimal.yaml`. -/
def bitwiseTy (d1 d2 : DecimalTy) : DecimalTy := ⟨max d1.p d2.p, 0⟩

/-- `ceil` and `floor` in `functions_rounding_decimal.yaml`. -/
def ceilTy (d : DecimalTy) : DecimalTy := ⟨min (d.p - d.s + 1) 38, 0⟩

def floorTy (d : DecimalTy) : DecimalTy := ceilTy d

/-- `round` in `functions_rounding_decimal.yaml`. -/
def roundTy (d : DecimalTy) : DecimalTy := ⟨min (d.p + 1) 38, d.s⟩

/-! ## Runtime semantics -/

/-- Scale `x` (at scale `d1.s`) up to `max d1.s d2.s`. -/
def alignLeft (d1 d2 : DecimalTy) (x : Int) : Int := x * (10 ^ (max d1.s d2.s - d1.s) : Nat)

/-- Scale `y` (at scale `d2.s`) up to `max d1.s d2.s`. -/
def alignRight (d1 d2 : DecimalTy) (y : Int) : Int := y * (10 ^ (max d1.s d2.s - d2.s) : Nat)

/-- Exact unscaled sum at scale `max d1.s d2.s`. -/
def addExact (d1 d2 : DecimalTy) (x y : Int) : Int := alignLeft d1 d2 x + alignRight d1 d2 y

/-- Exact unscaled difference at scale `max d1.s d2.s`. -/
def subExact (d1 d2 : DecimalTy) (x y : Int) : Int := alignLeft d1 d2 x - alignRight d1 d2 y

/-- Exact unscaled product at scale `d1.s + d2.s`. -/
def mulExact (x y : Int) : Int := x * y

/-- Exact unscaled remainder at scale `max d1.s d2.s` under `TRUNCATE` division. -/
def modTrunc (d1 d2 : DecimalTy) (x y : Int) : Int :=
  Int.tmod (alignLeft d1 d2 x) (alignRight d1 d2 y)

/-- Exact unscaled remainder at scale `max d1.s d2.s` under `FLOOR` division. -/
def modFloor (d1 d2 : DecimalTy) (x y : Int) : Int :=
  Int.fmod (alignLeft d1 d2 x) (alignRight d1 d2 y)

/-- `ceil(x / 10^s)` as an integer (scale 0). -/
def ceilDecimal (d : DecimalTy) (x : Int) : Int := -(Int.fdiv (-x) (10 ^ d.s : Nat))

/-- `floor(x / 10^s)` as an integer (scale 0). -/
def floorDecimal (d : DecimalTy) (x : Int) : Int := Int.fdiv x (10 ^ d.s : Nat)

/-- Rounding modes of `round` in `functions_rounding_decimal.yaml`. -/
inductive RoundingMode where
  | tieToEven
  | tieAwayFromZero
  | truncate
  | ceiling
  | floor
  | awayFromZero
  deriving DecidableEq, Repr

/-- Round unscaled `x` (at scale `d.s`) to `k` fractional digits, returning an
unscaled integer at scale `d.s`. -/
def roundDecimal (mode : RoundingMode) (d : DecimalTy) (x : Int) (k : Int) : Int :=
  if (d.s : Int) ≤ k then x
  else
    let step : Nat := 10 ^ ((d.s : Int) - k).toNat
    match mode with
    | .ceiling => (-(Int.fdiv (-x) step)) * step
    | .floor => (Int.fdiv x step) * step
    | .truncate => (Int.tdiv x step) * step
    | .awayFromZero =>
        if 0 ≤ x then (-(Int.fdiv (-x) step)) * step else (Int.fdiv x step) * step
    | .tieAwayFromZero =>
        let q : Nat := (x.natAbs + step / 2) / step
        let mag : Int := (q * step : Nat)
        if 0 ≤ x then mag else -mag
    | .tieToEven =>
        let q0 : Nat := x.natAbs / step
        let r : Nat := x.natAbs % step
        let half : Nat := step / 2
        let q : Nat :=
          if r > half then q0 + 1
          else if r < half then q0
          else if q0 % 2 == 0 then q0 else q0 + 1
        let mag : Int := (q * step : Nat)
        if 0 ≤ x then mag else -mag

/-- 128-bit two's-complement bitwise operations (`type_classes.md`,
`tests/cases/arithmetic_decimal/bitwise_*.test`). -/
def bitwiseAnd (x y : Int) : Int := (BitVec.ofInt 128 x &&& BitVec.ofInt 128 y).toInt
def bitwiseOr (x y : Int) : Int := (BitVec.ofInt 128 x ||| BitVec.ofInt 128 y).toInt
def bitwiseXor (x y : Int) : Int := (BitVec.ofInt 128 x ^^^ BitVec.ofInt 128 y).toInt

end Substrait.Decimal
