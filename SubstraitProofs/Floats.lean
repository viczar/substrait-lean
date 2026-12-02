-- SPDX-License-Identifier: Apache-2.0
import Substrait.Floats
import SubstraitProofs.Sort

/-!
# Integer rounding, `Cast` nullability, and IEEE 754 float proofs

Machine-checked results:
* **Integer `round` (`functions_rounding.yaml`):** overflows `i8`, `i16`,
  `i32`, and `i64` at both ends of the range under nearest and directional
  rounding (`127 -> 130`, `-128 -> -130`, etc.), despite declaring no
  `overflow` option. Only `TRUNCATE` is overflow-free.
* **`Cast` (`algebra.proto`):** `FAILURE_BEHAVIOR_RETURN_NULL` is provably
  unsound whenever `Cast.type` is non-nullable and conversion can fail.
* **IEEE 754 floats (`NaN`, `-0.0`):**
  - IEEE `<=` is neither total (`NaN`) nor antisymmetric (`-0.0` vs `+0.0`).
  - Sorting with IEEE `<=` violates `Sorted`; sorting with `¬(y < x)` (as
    standard strict-weak-order comparators do) leaves finite numbers out of
    order (`[2, NaN, 1]` stays `[2, NaN, 1]`).
  - Set operations using IEEE `==` fail to deduplicate `NaN`, drop `NaN` from
    `{NaN} ∩ {NaN}`, and keep `NaN` in `{NaN} \ {NaN}`.
  - A total order placing `NaN` above `+∞` restores `Sorted` for `insertionSort`.
-/

namespace Substrait.Floats

open Substrait.Decimal

/-! ## Integer `round` (`functions_rounding.yaml`) -/

/-- Every integer width `i8`, `i16`, `i32`, `i64` overflows `round(x, -1)` at
both ends of its range under nearest and directional rounding, yet
`functions_rounding.yaml` declares no `overflow` option. -/
theorem intRound_overflows_all_widths :
    let widths := [8, 16, 32, 64]
    widths.all (fun bits =>
      let hi : Int := (2 ^ (bits - 1) : Nat) - 1
      let lo : Int := -((2 ^ (bits - 1) : Nat) : Int)
      Int.inBits bits hi && Int.inBits bits lo &&
      !Int.inBits bits (intRound .tieToEven hi (-1)) &&
      !Int.inBits bits (intRound .tieAwayFromZero hi (-1)) &&
      !Int.inBits bits (intRound .ceiling hi (-1)) &&
      !Int.inBits bits (intRound .awayFromZero hi (-1)) &&
      !Int.inBits bits (intRound .tieToEven lo (-1)) &&
      !Int.inBits bits (intRound .tieAwayFromZero lo (-1)) &&
      !Int.inBits bits (intRound .floor lo (-1)) &&
      !Int.inBits bits (intRound .awayFromZero lo (-1))) = true := by
  decide

/-- Concrete values for `i8`: `round(127, -1) = 130` and `round(-128, -1) = -130`. -/
theorem intRound_i8_witnesses :
    intRound .tieToEven 127 (-1) = 130 ∧
    intRound .tieToEven (-128) (-1) = -130 ∧
    Int.inBits 8 130 = false ∧
    Int.inBits 8 (-130) = false := by
  decide

/-- `TRUNCATE` is overflow-free for every integer width `bits ≥ 1`, every value
`x` in `iN`, and every `s : Int`. -/
theorem intRound_truncate_sound {bits : Nat} {x : Int} (hx : Int.inBits bits x = true) (s : Int) :
    Int.inBits bits (intRound .truncate x s) = true := by
  simp only [Int.inBits, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
  simp only [intRound, roundDecimal]
  split
  · exact hx
  · let step : Nat := 10 ^ ((0 : Int) - s).toNat
    change -(2 ^ (bits - 1) : Int) ≤ x.tdiv step * step ∧ x.tdiv step * step < (2 ^ (bits - 1) : Int)
    have hle : x.natAbs.div step * step ≤ x.natAbs := Nat.div_mul_le_self _ _
    have hnat : (x.tdiv step * step).natAbs ≤ x.natAbs := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_tdiv] using hle
    have hlo : -((x.natAbs : Int)) ≤ x.tdiv step * step := by omega
    have hhi : x.tdiv step * step ≤ (x.natAbs : Int) := by omega
    cases x with
    | ofNat n =>
        simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at hx hlo hhi ⊢
        omega
    | negSucc n =>
        have hdiv : (Int.negSucc n).tdiv (step : Int) ≤ 0 := by
          show Int.negOfNat ((n + 1) / step) ≤ 0
          cases (n + 1) / step with
          | zero => decide
          | succ m => exact Int.le_of_lt (Int.negSucc_lt_zero m)
        have hnonpos : (Int.negSucc n).tdiv (step : Int) * (step : Int) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg hdiv (Int.natCast_nonneg step)
        simp only [Int.natAbs_negSucc] at hlo
        have hneg : -((n + 1 : Nat) : Int) = Int.negSucc n := by omega
        omega

/-! ## `Cast` nullability (`proto/substrait/algebra.proto:1518`) -/

/-- `Cast` with `FAILURE_BEHAVIOR_RETURN_NULL` is unsound whenever `target` is
non-nullable and conversion can fail on a valid input. -/
theorem cast_returnNull_unsound_of_required {src target : Ty}
    {convert : Value → Option Value} {v : Value}
    (hsrc : Value.check v src = true) (hv : v ≠ .null) (hfail : convert v = none)
    (hreq : target.nullable = false) :
    ¬ CastSound src target convert .returnNull := by
  intro hsound
  have heval : evalCast convert .returnNull v = some .null := by
    cases v with
    | null => exact absurd rfl hv
    | _ => simp [evalCast, hfail]
  have h := hsound v .null hsrc heval
  simp [Value.check, hreq] at h

/-- Concrete instance: `Cast("abc" : string -> i32 [REQUIRED], RETURN_NULL)`
returns `null` into a non-nullable `i32`. -/
theorem cast_string_to_required_i32_unsound :
    let convert : Value → Option Value := fun _ => none
    ¬ CastSound (.prim .string false) (.prim .i32 false) convert .returnNull :=
  cast_returnNull_unsound_of_required (v := .str "abc") (by decide) (by decide) rfl rfl

/-! ## IEEE 754 `NaN` and `-0.0` in `SortRel` and `SetRel` -/

/-- IEEE `<=` is not total because `NaN` is unordered with every value. -/
theorem fpLe_not_total : fpLe .nan (.finite 0) = false ∧ fpLe (.finite 0) .nan = false := by
  decide

/-- IEEE `<=` is not antisymmetric because `-0.0` and `+0.0` compare equal
despite distinct representations. -/
theorem fpLe_not_antisymm :
    fpLe .negZero .posZero = true ∧ fpLe .posZero .negZero = true ∧ Fp.negZero ≠ Fp.posZero := by
  decide

/-- Sorting with IEEE `<=` produces an unsorted list (`NaN` violates `Sorted`). -/
theorem insertionSort_fpLe_unsorted : ¬ Sorted fpLe (insertionSort fpLe [.finite 0, .nan]) := by
  intro h; simp [insertionSort, insertSorted, Sorted, fpLe, fpLt, fpEq] at h

/-- Sorting with `¬(y < x)` (a strict-weak-ordering `<` comparator) corrupts
the relative order of finite numbers: `2` remains before `1` across `NaN`. -/
theorem insertionSort_notFpLt_corrupts_finites :
    insertionSort (fun a b => !fpLt b a) [.finite 2, .nan, .finite 1] =
      [.finite 2, .nan, .finite 1] := by
  decide

/-- Under IEEE `==`, `NaN` breaks `SetRel` identities: `UNION DISTINCT` keeps
duplicate `NaN`s, `{NaN} ∩ {NaN} = ∅`, and `{NaN} \ {NaN} = {NaN}`. -/
theorem fpEq_breaks_setops :
    dedupBy fpEq [.nan, .nan] = [.nan, .nan] ∧
    interBy fpEq [.nan] [.nan] = [] ∧
    minusBy fpEq [.nan] [.nan] = [.nan] := by
  decide

/-- A total order placing `NaN` above `+∞` restores totality and `Sorted` for
`insertionSort`. -/
theorem fpTotalLe_total (a b : Fp) : (fpTotalLe a b || fpTotalLe b a) = true := by
  cases a <;> cases b <;> simp [fpTotalLe, Fp.totalRank] <;> omega

theorem insertionSort_fpTotalLe_sorted (l : List Fp) :
    Sorted fpTotalLe (insertionSort fpTotalLe l) :=
  sorted_insertionSort fpTotalLe_total l

end Substrait.Floats
