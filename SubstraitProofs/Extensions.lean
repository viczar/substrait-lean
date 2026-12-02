-- SPDX-License-Identifier: Apache-2.0
import Substrait.Extensions
import SubstraitProofs.Lemmas

/-!
# Extension nullability, `VARCHAR` bounds, and temporal range proofs

Machine-checked theorems and counterexamples against three cross-cutting
contracts in the extension YAMLs:

1. **Nullability handling (`scalar_functions.md`):**
   * Any scalar function that can produce `null` on non-null inputs — such as
     the 43 implementations in `functions_arithmetic.yaml`,
     `functions_logarithmic.yaml`, and `unsigned_integers.yaml` with
     `on_domain_error: [..., NULL, ...]` or `on_division_by_zero: [..., NULL, ...]`
     (substrait-io/substrait#990) — is provably unsound under `MIRROR`.
   * Any aggregate function that returns `null` on an empty group — such as
     `string_agg` in `functions_string.yaml`, which omits `nullability` and
     defaults to `MIRROR` — is provably unsound under `MIRROR`.
   * Any function returning `null` on an empty input/frame — such as
     `first_value` / `last_value` in `functions_arithmetic.yaml`
     (substrait-io/substrait#1336) — is provably unsound under
     `DECLARED_OUTPUT` with a non-nullable return type.
2. **`VARCHAR<L>` length-changing functions (`functions_string.yaml`):**
   * `substring` preserves `s.length ≤ L1`.
   * `concat`, `repeat`, and `lpad` violate their declared `varchar<L1>`
     return type (substrait-io/substrait#802 and unfiled siblings).
3. **`date` into `precision_timestamp<P>` (`type_classes.md`,
   `functions_datetime.yaml`):**
   * Every valid `date` (`1000-01-01`..`9999-12-31`) fits in
     `precision_timestamp<P>` **if and only if `P ≤ 7`**.
   * At `P = 8`, `9999-12-31` overflows; at `P = 12` (picoseconds), even
     `2026-01-01` overflows `add(date, interval_day<12>)` with a zero interval.
-/

namespace Substrait.Extensions

/-! ## Nullability handling -/

/-- Any scalar function that can return `null` when given non-null arguments
cannot be sound under `MIRROR` (substrait-io/substrait#990). -/
theorem mirror_scalar_unsound_of_null {retBase : Ty} {impl : List Value → Option Value}
    {argTys : List Ty} {args : List Value}
    (hnonnull : ∀ t ∈ argTys, t.nullable = false)
    (hargs : Value.checkRow args argTys = true)
    (hnull : impl args = some .null) :
    ¬ ScalarNullSound .mirror false retBase impl := by
  intro hsound
  have h := hsound argTys args .null hargs hnull
  have hany : (argTys.map Ty.nullable).any id = false := by
    simp only [List.any_eq_false, List.mem_map, id_eq]
    rintro _ ⟨t, ht, rfl⟩
    simp [hnonnull t ht]
  simp [deriveNullability, hany] at h

/-- Concrete instance: integer `divide` with `on_division_by_zero: NULL`
(`functions_arithmetic.yaml`, `unsigned_integers.yaml`). -/
def intDivNullOnZero : List Value → Option Value
  | [.int x, .int y] => if y = 0 then some .null else some (.int (Int.tdiv x y))
  | _ => none

theorem intDivNullOnZero_mirror_unsound :
    ¬ ScalarNullSound .mirror false (.prim .i64 false) intDivNullOnZero :=
  mirror_scalar_unsound_of_null (argTys := [.prim .i64 false, .prim .i64 false])
    (args := [.int 1, .int 0]) (by simp [Ty.nullable]) (by decide) rfl

/-- Any aggregate that returns `null` on an empty group cannot be sound under
`MIRROR` (e.g. `string_agg` in `functions_string.yaml`, which omits
`nullability` and therefore defaults to `MIRROR`). -/
theorem mirror_agg_unsound_of_empty_null {retBase : Ty}
    {impl : List (List Value) → Option Value} {argTys : List Ty}
    (hnonnull : ∀ t ∈ argTys, t.nullable = false)
    (hnull : impl [] = some .null) :
    ¬ AggNullSound .mirror false retBase impl := by
  intro hsound
  have h := hsound argTys [] .null (by simp) hnull
  have hany : (argTys.map Ty.nullable).any id = false := by
    simp only [List.any_eq_false, List.mem_map, id_eq]
    rintro _ ⟨t, ht, rfl⟩
    simp [hnonnull t ht]
  simp [deriveNullability, hany] at h

/-- Any aggregate or window function that returns `null` on an empty group/frame
cannot be sound under `DECLARED_OUTPUT` with a non-nullable return type
(e.g. `first_value` / `last_value`, substrait-io/substrait#1336). -/
theorem declaredOutput_nonnull_unsound_of_empty_null {retBase : Ty}
    {impl : List (List Value) → Option Value} (argTys : List Ty)
    (hnull : impl [] = some .null) :
    ¬ AggNullSound .declaredOutput false retBase impl := by
  intro hsound
  have h := hsound argTys [] .null (by simp) hnull
  simp [deriveNullability] at h

/-- Concrete instance: `string_agg` (`extensions/functions_string.yaml:1579`). -/
def stringAggImpl : List (List Value) → Option Value
  | [] => some .null
  | [.str s, .str sep] :: rest =>
      let strs := s :: rest.filterMap fun | [.str x, _] => some x | _ => none
      some (.str (String.intercalate sep strs))
  | _ => none

theorem stringAgg_mirror_unsound :
    ¬ AggNullSound .mirror false (.prim .string false) stringAggImpl :=
  mirror_agg_unsound_of_empty_null (argTys := [.prim .string false, .prim .string false])
    (by simp [Ty.nullable]) rfl

/-! ## `VARCHAR<L>` length preservation -/

/-- `substring(varchar<L1>, start, len) -> varchar<L1>` is length-sound. -/
theorem varcharSubstring_sound {L : Nat} {s : String} (hs : Value.check (.str s) (.prim (.varchar L) false) = true)
    (start len : Nat) :
    Value.check (.str (varcharSubstring s start len)) (.prim (.varchar L) false) = true := by
  simp only [Value.check, Prim.admits, decide_eq_true_eq] at hs ⊢
  simp only [varcharSubstring, String.length_ofList, List.length_take, List.length_drop,
    String.length_toList]
  omega

/-- `concat(varchar<L1>...) -> varchar<L1>` violates `VARCHAR<L1>`
(substrait-io/substrait#802). -/
theorem varcharConcat_unsound :
    let t := Ty.prim (.varchar 1) false
    Value.check (.str "a") t = true ∧ Value.check (.str "b") t = true ∧
      Value.check (.str (varcharConcat "a" "b")) t = false := by
  decide

/-- `repeat(varchar<L1>, i64) -> varchar<L1>` violates `VARCHAR<L1>`. -/
theorem varcharRepeat_unsound :
    let t := Ty.prim (.varchar 1) false
    Value.check (.str "a") t = true ∧
      Value.check (.str (varcharRepeat "a" 2)) t = false := by
  decide

/-- `lpad(varchar<L1>, i32, varchar<L2>) -> varchar<L1>` violates `VARCHAR<L1>`. -/
theorem varcharLpad_unsound :
    let t := Ty.prim (.varchar 1) false
    Value.check (.str "a") t = true ∧
      Value.check (.str (varcharLpad "a" 3 'x')) t = false := by
  decide

/-! ## Temporal ranges (`date` vs `precision_timestamp<P>`) -/

/-- **Exact embedding threshold:** every valid `date` (`1000-01-01`..`9999-12-31`)
fits in `precision_timestamp<P>` if and only if `P ≤ 7`. -/
theorem date_embeds_timestamp_iff (p : Nat) :
    (∀ d : Int, dateMin ≤ d → d ≤ dateMax →
      precisionTimestampAdmits p (dateToTimestamp p d) = true) ↔ p ≤ 7 := by
  constructor
  · intro h
    by_cases hp : p ≤ 7
    · exact hp
    · exfalso
      have hp8 : 8 ≤ p := by omega
      have hmax := h dateMax (by decide) (by decide)
      simp only [precisionTimestampAdmits, Int.inBits, dateToTimestamp, dateMax,
        Bool.and_eq_true] at hmax
      have hlt : 2932896 * 86400 * ((10 ^ p : Nat) : Int) < (2 ^ (64 - 1) : Int) :=
        of_decide_eq_true hmax.2.2
      have hpow : ((10 ^ 8 : Nat) : Int) ≤ ((10 ^ p : Nat) : Int) :=
        Int.ofNat_le.2 (Nat.pow_le_pow_right (by decide) hp8)
      have hmul : 2932896 * 86400 * ((10 ^ 8 : Nat) : Int) ≤ 2932896 * 86400 * ((10 ^ p : Nat) : Int) :=
        Int.mul_le_mul_of_nonneg_left hpow (by decide)
      have hbig : (2 ^ (64 - 1) : Int) ≤ 2932896 * 86400 * ((10 ^ 8 : Nat) : Int) := by decide
      omega
  · intro hp d hlo hhi
    simp only [precisionTimestampAdmits, Int.inBits, dateToTimestamp,
      Bool.and_eq_true, decide_eq_true_eq]
    have h12 : p ≤ 12 := by omega
    have hpow : (10 ^ p : Nat) ≤ 10 ^ 7 := Nat.pow_le_pow_right (by decide) hp
    have hpow_int : ((10 ^ p : Nat) : Int) ≤ (10 ^ 7 : Nat) := Int.ofNat_le.2 hpow
    have hpow_pos : (0 : Int) ≤ (10 ^ p : Nat) := Int.natCast_nonneg _
    have hmin_bound : -(2 ^ (64 - 1) : Int) ≤ dateMin * 86400 * (10 ^ 7 : Nat) := by decide
    have hmax_bound : dateMax * 86400 * (10 ^ 7 : Nat) < (2 ^ (64 - 1) : Int) := by decide
    have hlo' : dateMin * 86400 * (10 ^ p : Nat) ≤ d * 86400 * (10 ^ p : Nat) :=
      Int.mul_le_mul_of_nonneg_right (by omega) hpow_pos
    have hhi' : d * 86400 * (10 ^ p : Nat) ≤ dateMax * 86400 * (10 ^ p : Nat) :=
      Int.mul_le_mul_of_nonneg_right (by omega) hpow_pos
    have hmin_scale : dateMin * 86400 * (10 ^ 7 : Nat) ≤ dateMin * 86400 * (10 ^ p : Nat) :=
      Int.mul_le_mul_of_nonpos_left (by decide) hpow_int
    have hmax_scale : dateMax * 86400 * (10 ^ p : Nat) ≤ dateMax * 86400 * (10 ^ 7 : Nat) :=
      Int.mul_le_mul_of_nonneg_left hpow_int (by decide)
    exact ⟨h12, decide_eq_true (Int.le_trans hmin_bound (Int.le_trans hmin_scale hlo')),
      decide_eq_true (Int.lt_of_le_of_lt (Int.le_trans hhi' hmax_scale) hmax_bound)⟩

/-- Concrete witnesses: `9999-12-31` overflows `precision_timestamp<8>`,
`1000-01-01` overflows `precision_timestamp<9>` (nanoseconds), and `2026-01-01`
overflows `precision_timestamp<12>` (picoseconds, e.g. `add(date, 0 days)`). -/
theorem date_overflow_witnesses :
    precisionTimestampAdmits 8 (dateToTimestamp 8 dateMax) = false ∧
    precisionTimestampAdmits 9 (dateToTimestamp 9 dateMin) = false ∧
    precisionTimestampAdmits 12 (dateToTimestamp 12 date2026Jan1) = false ∧
    Value.check (.int date2026Jan1) (.prim .date false) = true := by
  decide

end Substrait.Extensions
