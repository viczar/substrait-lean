-- SPDX-License-Identifier: Apache-2.0
import Substrait.Decimal

/-!
# Decimal arithmetic and rounding proofs

Machine-checked theorems and counterexamples against the decimal signatures in
`extensions/functions_arithmetic_decimal.yaml`,
`extensions/functions_rounding_decimal.yaml`, and
`site/docs/expressions/scalar_functions.md`.

Summary of results:
* **Well-formedness:** all nine extension formulas (`add`, `subtract`,
  `multiply`, `divide`, `modulus`, `bitwise_*`, `ceil`, `floor`, `round`)
  preserve `1 ≤ P ≤ 38 ∧ 0 ≤ S ≤ P` for every valid input pair. The worked
  division example in `scalar_functions.md` does not (#1216).
* **`add` / `subtract`:** exact and overflow-free when `init_prec ≤ 38`;
  can overflow even when adding `0` above precision 38 because `min_scale = 6`
  takes integer digits.
* **`multiply`:** `P1 + P2` digits always suffice; the `+ 1` in `P1 + P2 + 1`
  is redundant and forces lossy scale reduction at `P1 + P2 = 38`
  (e.g. `DECIMAL<19, 10> * DECIMAL<19, 10>` derives `DECIMAL<38, 19>` even
  though the exact product always fits in `DECIMAL<38, 20>`).
* **`divide`:** provides at least `P1 - S1 + S2` integer digits whenever
  `P1 - S1 + S2 ≤ 32`, but `x / 1` overflows for `DECIMAL<33, 0> / DECIMAL<1, 0>`
  because `min_scale = 6` leaves only 32 integer digits.
* **`modulus`:** `init_prec ≤ 38` holds universally, so the `init_prec > 38`
  borrowing lines in the YAML are dead code. Under `TRUNCATE` division,
  `modulus` is exact and never overflows (making its `overflow` option
  unreachable); under `FLOOR` division, `(-0.1) mod 9 = 8.9` overflows
  `DECIMAL<1, 1>`.
* **`ceil` / `floor`:** always overflow-free, even at `P = 38`.
* **`round`:** sound under nearest/truncate rounding when `P < 38`, overflows
  at `P = 38` (with no `overflow` option), and overflows even at `P = 1` under
  directional rounding (`CEILING`, `FLOOR`, `AWAY_FROM_ZERO`) with negative `s`.
* **`bitwise_*`:** `bitwise_and` on non-negative decimals is always sound, but
  two's-complement `bitwise_and` (`-9 & -8 = -16`), `bitwise_or` (`8 | 7 = 15`),
  and `bitwise_xor` (`8 ^ 7 = 15`) all overflow `DECIMAL<max(P1, P2), 0>`,
  even at `P = 38`, with no `overflow` option.
-/

namespace Substrait.Decimal

/-! ## Well-formedness -/

theorem DecimalTy.wf_iff {d : DecimalTy} : d.wf = true ↔ 1 ≤ d.p ∧ d.p ≤ 38 ∧ d.s ≤ d.p := by
  simp [DecimalTy.wf, Bool.and_eq_true, and_assoc]

theorem DecimalTy.wf_eq_prim (d : DecimalTy) : d.wf = (Prim.decimal d.p d.s).wf := rfl

theorem DecimalTy.admits_iff {d : DecimalTy} {v : Int} : d.admits v = true ↔ v.natAbs < 10 ^ d.p := by
  simp [DecimalTy.admits]

theorem borrow_wf {initPrec initScale : Nat} (h1 : 1 ≤ initPrec) (h2 : initScale ≤ initPrec) :
    (borrow initPrec initScale).wf = true := by
  rw [DecimalTy.wf_iff]
  simp only [borrow]
  split <;> omega

theorem addTy_wf (d1 d2 : DecimalTy) : (addTy d1 d2).wf = true :=
  borrow_wf (by simp [addInitPrec]) (by simp [addInitPrec, addInitScale]; omega)

theorem subTy_wf (d1 d2 : DecimalTy) : (subTy d1 d2).wf = true := addTy_wf d1 d2

theorem mulTy_wf {d1 d2 : DecimalTy} (h1 : d1.wf = true) (h2 : d2.wf = true) :
    (mulTy d1 d2).wf = true := by
  rw [DecimalTy.wf_iff] at h1 h2
  exact borrow_wf (by omega) (by omega)

theorem divTy_wf {d1 d2 : DecimalTy} (h1 : d1.wf = true) (h2 : d2.wf = true) :
    (divTy d1 d2).wf = true := by
  rw [DecimalTy.wf_iff] at h1 h2
  exact borrow_wf (by simp [divInitPrec, divInitScale]; omega) (by simp [divInitPrec])

theorem modTy_wf {d1 d2 : DecimalTy} (h1 : d1.wf = true) (h2 : d2.wf = true) :
    (modTy d1 d2).wf = true := by
  rw [DecimalTy.wf_iff] at h1 h2
  exact borrow_wf (by simp [modInitPrec, modInitScale]; omega) (by simp [modInitPrec])

theorem bitwiseTy_wf {d1 d2 : DecimalTy} (h1 : d1.wf = true) (h2 : d2.wf = true) :
    (bitwiseTy d1 d2).wf = true := by
  rw [DecimalTy.wf_iff] at h1 h2 ⊢
  simp only [bitwiseTy]
  omega

theorem ceilTy_wf (d : DecimalTy) : (ceilTy d).wf = true := by
  rw [DecimalTy.wf_iff]
  simp only [ceilTy]
  omega

theorem floorTy_wf (d : DecimalTy) : (floorTy d).wf = true := ceilTy_wf d

theorem roundTy_wf {d : DecimalTy} (h : d.wf = true) : (roundTy d).wf = true := by
  rw [DecimalTy.wf_iff] at h ⊢
  simp only [roundTy]
  omega

/-- The worked division formula in `scalar_functions.md` is not well-formed:
it has no precision cap (substrait-io/substrait#1216). -/
theorem divDocTy_not_wf : (divDocTy ⟨10, 0⟩ ⟨30, 0⟩).wf = false := by decide

theorem addTy_comm (d1 d2 : DecimalTy) : addTy d1 d2 = addTy d2 d1 := by
  simp [addTy, addInitPrec, addInitScale, Nat.max_comm]

theorem mulTy_comm (d1 d2 : DecimalTy) : mulTy d1 d2 = mulTy d2 d1 := by
  simp [mulTy, Nat.add_comm]

/-! ## Helpers -/

theorem pow10_pos (n : Nat) : 0 < 10 ^ n := Nat.pow_pos (by decide)

theorem pow10_mono {a b : Nat} (h : a ≤ b) : 10 ^ a ≤ 10 ^ b :=
  Nat.pow_le_pow_right (by decide) h

theorem alignLeft_natAbs_lt {d1 d2 : DecimalTy} {x : Int}
    (h1 : d1.wf = true) (hx : d1.admits x = true) :
    (alignLeft d1 d2 x).natAbs < 10 ^ (max d1.s d2.s + (d1.p - d1.s)) := by
  rw [DecimalTy.wf_iff] at h1
  rw [DecimalTy.admits_iff] at hx
  simp only [alignLeft, Int.natAbs_mul, Int.natAbs_natCast]
  have hmul : x.natAbs * 10 ^ (max d1.s d2.s - d1.s) < 10 ^ d1.p * 10 ^ (max d1.s d2.s - d1.s) :=
    Nat.mul_lt_mul_of_pos_right hx (pow10_pos _)
  rw [← Nat.pow_add] at hmul
  have hexp : d1.p + (max d1.s d2.s - d1.s) = max d1.s d2.s + (d1.p - d1.s) := by omega
  rwa [hexp] at hmul

theorem alignRight_natAbs_lt {d1 d2 : DecimalTy} {y : Int}
    (h2 : d2.wf = true) (hy : d2.admits y = true) :
    (alignRight d1 d2 y).natAbs < 10 ^ (max d1.s d2.s + (d2.p - d2.s)) := by
  rw [DecimalTy.wf_iff] at h2
  rw [DecimalTy.admits_iff] at hy
  simp only [alignRight, Int.natAbs_mul, Int.natAbs_natCast]
  have hmul : y.natAbs * 10 ^ (max d1.s d2.s - d2.s) < 10 ^ d2.p * 10 ^ (max d1.s d2.s - d2.s) :=
    Nat.mul_lt_mul_of_pos_right hy (pow10_pos _)
  rw [← Nat.pow_add] at hmul
  have hexp : d2.p + (max d1.s d2.s - d2.s) = max d1.s d2.s + (d2.p - d2.s) := by omega
  rwa [hexp] at hmul

theorem borrow_eq_of_le {initPrec initScale : Nat} (h : initPrec ≤ 38) :
    borrow initPrec initScale = ⟨initPrec, initScale⟩ := by
  have hnot : ¬ (38 < initPrec) := by omega
  simp [borrow, hnot, Nat.min_eq_left h]

/-! ## `add` and `subtract` -/

/-- When `init_prec ≤ 38`, decimal `add` is exact and never overflows. -/
theorem add_exact_sound {d1 d2 : DecimalTy} {x y : Int}
    (h1 : d1.wf = true) (h2 : d2.wf = true) (hle : addInitPrec d1 d2 ≤ 38)
    (hx : d1.admits x = true) (hy : d2.admits y = true) :
    (addTy d1 d2).admits (addExact d1 d2 x y) = true := by
  rw [addTy, borrow_eq_of_le hle, DecimalTy.admits_iff]
  let k := max d1.s d2.s + max (d1.p - d1.s) (d2.p - d2.s)
  have ha : (alignLeft d1 d2 x).natAbs < 10 ^ k :=
    Nat.lt_of_lt_of_le (alignLeft_natAbs_lt h1 hx) (pow10_mono (by omega))
  have hb : (alignRight d1 d2 y).natAbs < 10 ^ k :=
    Nat.lt_of_lt_of_le (alignRight_natAbs_lt h2 hy) (pow10_mono (by omega))
  have hsum : (addExact d1 d2 x y).natAbs ≤ (alignLeft d1 d2 x).natAbs + (alignRight d1 d2 y).natAbs :=
    Int.natAbs_add_le _ _
  have hpow : 10 ^ addInitPrec d1 d2 = 10 ^ k * 10 := by
    simp [addInitPrec, addInitScale, k, Nat.pow_succ]
  change (addExact d1 d2 x y).natAbs < 10 ^ addInitPrec d1 d2
  omega

/-- When `init_prec ≤ 38`, decimal `subtract` is exact and never overflows. -/
theorem sub_exact_sound {d1 d2 : DecimalTy} {x y : Int}
    (h1 : d1.wf = true) (h2 : d2.wf = true) (hle : addInitPrec d1 d2 ≤ 38)
    (hx : d1.admits x = true) (hy : d2.admits y = true) :
    (subTy d1 d2).admits (subExact d1 d2 x y) = true := by
  rw [subTy, addTy, borrow_eq_of_le hle, DecimalTy.admits_iff]
  let k := max d1.s d2.s + max (d1.p - d1.s) (d2.p - d2.s)
  have ha : (alignLeft d1 d2 x).natAbs < 10 ^ k :=
    Nat.lt_of_lt_of_le (alignLeft_natAbs_lt h1 hx) (pow10_mono (by omega))
  have hb : (alignRight d1 d2 y).natAbs < 10 ^ k :=
    Nat.lt_of_lt_of_le (alignRight_natAbs_lt h2 hy) (pow10_mono (by omega))
  have hsub : (subExact d1 d2 x y).natAbs ≤ (alignLeft d1 d2 x).natAbs + (alignRight d1 d2 y).natAbs :=
    Int.natAbs_sub_le _ _
  have hpow : 10 ^ addInitPrec d1 d2 = 10 ^ k * 10 := by
    simp [addInitPrec, addInitScale, k, Nat.pow_succ]
  change (subExact d1 d2 x y).natAbs < 10 ^ addInitPrec d1 d2
  omega

/-- Above precision 38, `min_scale = 6` steals integer digits: adding `0` of
type `DECIMAL<38, 6>` to `10^32` of type `DECIMAL<38, 0>` derives
`DECIMAL<38, 6>` (32 integer digits) and overflows. -/
theorem add_zero_overflows :
    let d1 : DecimalTy := ⟨38, 0⟩
    let d2 : DecimalTy := ⟨38, 6⟩
    let x : Int := (10 ^ 32 : Nat)
    d1.wf = true ∧ d2.wf = true ∧ d1.admits x = true ∧ d2.admits 0 = true ∧
      addTy d1 d2 = ⟨38, 6⟩ ∧ (addTy d1 d2).admits (addExact d1 d2 x 0) = false := by
  decide

/-! ## `multiply` -/

/-- Exact products always fit in `P1 + P2` digits; the `+ 1` in `P1 + P2 + 1`
is mathematically redundant. -/
theorem mul_exact_fits_sum {d1 d2 : DecimalTy} {x y : Int}
    (hx : d1.admits x = true) (hy : d2.admits y = true) :
    (mulExact x y).natAbs < 10 ^ (d1.p + d2.p) := by
  rw [DecimalTy.admits_iff] at hx hy
  simp only [mulExact, Int.natAbs_mul, Nat.pow_add]
  exact Nat.mul_lt_mul'' hx hy

/-- When `P1 + P2 + 1 ≤ 38`, decimal `multiply` is exact and never overflows. -/
theorem mul_exact_sound {d1 d2 : DecimalTy} {x y : Int}
    (hle : d1.p + d2.p + 1 ≤ 38) (hx : d1.admits x = true) (hy : d2.admits y = true) :
    (mulTy d1 d2).admits (mulExact x y) = true := by
  rw [mulTy, borrow_eq_of_le hle, DecimalTy.admits_iff]
  exact Nat.lt_of_lt_of_le (mul_exact_fits_sum hx hy) (pow10_mono (by simp))

/-- Because of the redundant `+ 1`, `DECIMAL<19, 10> * DECIMAL<19, 10>` derives
`DECIMAL<38, 19>` (forcing lossy rounding of the 20th fractional digit) even
though every exact product fits in `DECIMAL<38, 20>`. -/
theorem mul_unnecessary_scale_loss :
    let d : DecimalTy := ⟨19, 10⟩
    mulTy d d = ⟨38, 19⟩ ∧ (⟨38, 20⟩ : DecimalTy).wf = true ∧
      ∀ x y : Int, d.admits x = true → d.admits y = true →
        (⟨38, 20⟩ : DecimalTy).admits (mulExact x y) = true := by
  refine ⟨by decide, by decide, fun x y hx hy => ?_⟩
  rw [DecimalTy.admits_iff]
  exact mul_exact_fits_sum hx hy

/-! ## `divide` -/

/-- Whenever `P1 - S1 + S2 ≤ 32`, `divTy` provides at least `P1 - S1 + S2`
integer digits (enough for any quotient `x / y` with `y ≠ 0`). -/
theorem divTy_int_digits {d1 d2 : DecimalTy} (h2 : d2.wf = true)
    (h32 : d1.p - d1.s + d2.s ≤ 32) :
    d1.p - d1.s + d2.s ≤ (divTy d1 d2).p - (divTy d1 d2).s := by
  rw [DecimalTy.wf_iff] at h2
  simp only [divTy, borrow, divInitPrec, divInitScale]
  by_cases hgt : 38 < d1.p - d1.s + d2.p + max 6 (d1.s + d2.p + 1) <;>
    simp only [hgt, ite_true, ite_false] <;> omega

/-- Dividing `10^32 : DECIMAL<33, 0>` by `1 : DECIMAL<1, 0>` derives
`DECIMAL<38, 6>` (only 32 integer digits) because `min_scale = 6`, so even
`x / 1` overflows. -/
theorem div_by_one_overflows :
    let d1 : DecimalTy := ⟨33, 0⟩
    let d2 : DecimalTy := ⟨1, 0⟩
    let x : Int := (10 ^ 32 : Nat)
    d1.wf = true ∧ d2.wf = true ∧ d1.admits x = true ∧ d2.admits 1 = true ∧
      divTy d1 d2 = ⟨38, 6⟩ ∧ (divTy d1 d2).admits (x * (10 ^ 6 : Nat)) = false := by
  decide

/-! ## `modulus` -/

/-- For every pair of valid decimals, `modulus`'s `init_prec` is at most 38. -/
theorem modTy_initPrec_le_38 {d1 d2 : DecimalTy} (h1 : d1.wf = true) (h2 : d2.wf = true) :
    modInitPrec d1 d2 ≤ 38 := by
  rw [DecimalTy.wf_iff] at h1 h2
  simp only [modInitPrec, modInitScale]
  omega

/-- Therefore the `init_prec > 38` scale-borrowing lines of `modulus` in
`functions_arithmetic_decimal.yaml` are dead code. -/
theorem modTy_no_borrow {d1 d2 : DecimalTy} (h1 : d1.wf = true) (h2 : d2.wf = true) :
    modTy d1 d2 = ⟨modInitPrec d1 d2, modInitScale d1 d2⟩ :=
  borrow_eq_of_le (modTy_initPrec_le_38 h1 h2)

/-- Under `TRUNCATE` division, decimal `modulus` is exact and **never overflows**
for any valid inputs with `y ≠ 0` — making its `overflow` option unreachable. -/
theorem mod_trunc_sound {d1 d2 : DecimalTy} {x y : Int}
    (h1 : d1.wf = true) (h2 : d2.wf = true)
    (hx : d1.admits x = true) (hy : d2.admits y = true) (hy0 : y ≠ 0) :
    (modTy d1 d2).admits (modTrunc d1 d2 x y) = true := by
  rw [modTy_no_borrow h1 h2, DecimalTy.admits_iff]
  simp only [modTrunc, Int.natAbs_tmod, modInitPrec, modInitScale]
  have ha := alignLeft_natAbs_lt (d2 := d2) h1 hx
  have hb := alignRight_natAbs_lt (d1 := d1) h2 hy
  have hbpos : 0 < (alignRight d1 d2 y).natAbs := by
    simp only [alignRight, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_pos (Int.natAbs_pos.2 hy0) (pow10_pos _)
  by_cases hcmp : d1.p - d1.s ≤ d2.p - d2.s
  · have hmin : min (d1.p - d1.s) (d2.p - d2.s) + max d1.s d2.s = max d1.s d2.s + (d1.p - d1.s) := by
      omega
    rw [hmin]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha
  · have hmin : min (d1.p - d1.s) (d2.p - d2.s) + max d1.s d2.s = max d1.s d2.s + (d2.p - d2.s) := by
      omega
    rw [hmin]
    exact Nat.lt_trans (Nat.mod_lt _ hbpos) hb

/-- Under `FLOOR` division, `(-0.1 : DECIMAL<1, 1>) mod (9 : DECIMAL<1, 0>) = 8.9`,
which overflows the derived `DECIMAL<1, 1>`. (`functions_arithmetic_decimal.yaml`
does not specify `TRUNCATE` vs `FLOOR`.) -/
theorem mod_floor_unsound :
    let d1 : DecimalTy := ⟨1, 1⟩
    let d2 : DecimalTy := ⟨1, 0⟩
    d1.wf = true ∧ d2.wf = true ∧ d1.admits (-1) = true ∧ d2.admits 9 = true ∧
      modTy d1 d2 = ⟨1, 1⟩ ∧ modFloor d1 d2 (-1) 9 = 89 ∧
      (modTy d1 d2).admits (modFloor d1 d2 (-1) 9) = false := by
  decide

/-! ## `ceil`, `floor`, and `round` -/

theorem fdiv_natAbs_lt {x : Int} {m k : Nat} (hm : 0 < m) (hx : x.natAbs < k * m) :
    (Int.fdiv x m).natAbs ≤ k := by
  cases x with
  | ofNat n =>
      have hdiv : Int.fdiv (Int.ofNat n) (m : Int) = ((n / m : Nat) : Int) :=
        (Int.ofNat_fdiv n m).symm
      rw [hdiv]
      simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at hx ⊢
      exact Nat.le_of_lt (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx))
  | negSucc n =>
      have hdiv : Int.fdiv (Int.negSucc n) (m : Int) = Int.negSucc (n / m) := by
        cases m with
        | zero => omega
        | succ m' => rfl
      rw [hdiv]
      simp only [Int.natAbs_negSucc] at hx ⊢
      have hlt : n / m < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      omega

/-- `floor` never overflows `DECIMAL<min(P - S + 1, 38), 0>`, even at `P = 38`. -/
theorem floor_sound {d : DecimalTy} {x : Int} (h : d.wf = true) (hx : d.admits x = true) :
    (floorTy d).admits (floorDecimal d x) = true := by
  rw [DecimalTy.wf_iff] at h
  rw [DecimalTy.admits_iff] at hx ⊢
  simp only [floorTy, ceilTy, floorDecimal]
  by_cases hs : d.s = 0
  · have hdiv : Int.fdiv x (10 ^ d.s : Nat) = x := by simp [hs]
    rw [hdiv]
    exact Nat.lt_of_lt_of_le hx (pow10_mono (by omega))
  · have hmin : min (d.p - d.s + 1) 38 = d.p - d.s + 1 := by omega
    rw [hmin]
    have hsplit : 10 ^ d.p = 10 ^ (d.p - d.s) * 10 ^ d.s := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hsplit] at hx
    have hle := fdiv_natAbs_lt (pow10_pos d.s) hx
    have hstep : 10 ^ (d.p - d.s) < 10 ^ (d.p - d.s + 1) := by
      rw [Nat.pow_succ]; have := pow10_pos (d.p - d.s); omega
    omega

/-- `ceil` never overflows `DECIMAL<min(P - S + 1, 38), 0>`, even at `P = 38`. -/
theorem ceil_sound {d : DecimalTy} {x : Int} (h : d.wf = true) (hx : d.admits x = true) :
    (ceilTy d).admits (ceilDecimal d x) = true := by
  have hneg : d.admits (-x) = true := by simpa [DecimalTy.admits] using hx
  have hf := floor_sound h hneg
  rw [DecimalTy.admits_iff] at hf ⊢
  simpa [ceilDecimal, floorDecimal, floorTy, Int.natAbs_neg] using hf

theorem nearest_step_bound {m p shift : Nat} (hm : m < 10 ^ p) :
    ((m + 10 ^ shift / 2) / 10 ^ shift) * 10 ^ shift ≤ 10 ^ p := by
  by_cases hcmp : shift ≤ p
  · have hsplit : 10 ^ p = 10 ^ (p - shift) * 10 ^ shift := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpos := pow10_pos shift
    have hlt : m + 10 ^ shift / 2 < (10 ^ (p - shift) + 1) * 10 ^ shift := by
      rw [Nat.add_mul, Nat.one_mul, ← hsplit]; omega
    have hq : (m + 10 ^ shift / 2) / 10 ^ shift ≤ 10 ^ (p - shift) :=
      Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt))
    calc ((m + 10 ^ shift / 2) / 10 ^ shift) * 10 ^ shift
        ≤ 10 ^ (p - shift) * 10 ^ shift := Nat.mul_le_mul_right _ hq
      _ = 10 ^ p := hsplit.symm
  · have h10 : 10 ^ p * 10 ≤ 10 ^ shift := by
      rw [← Nat.pow_succ]; exact pow10_mono (by omega)
    have hlt : m + 10 ^ shift / 2 < 10 ^ shift := by omega
    rw [Nat.div_eq_of_lt hlt]
    simp

/-- Under nearest rounding (`TIE_AWAY_FROM_ZERO`, `TIE_TO_EVEN`) or `TRUNCATE`,
`round`'s `P + 1` precision is sound for every `P < 38` and every `k : Int`. -/
theorem round_nearest_sound_lt_38 {mode : RoundingMode}
    (hmode : mode = .tieAwayFromZero ∨ mode = .tieToEven ∨ mode = .truncate)
    {d : DecimalTy} {x : Int} (h : d.wf = true) (hlt : d.p < 38) (hx : d.admits x = true)
    (k : Int) : (roundTy d).admits (roundDecimal mode d x k) = true := by
  rw [DecimalTy.wf_iff] at h
  rw [DecimalTy.admits_iff] at hx ⊢
  have hmin : (roundTy d).p = d.p + 1 := by simp [roundTy]; omega
  rw [hmin]
  have hpow : 10 ^ d.p < 10 ^ (d.p + 1) := by rw [Nat.pow_succ]; have := pow10_pos d.p; omega
  simp only [roundDecimal]
  split
  · omega
  · rename_i hlt_k
    let shift : Nat := ((d.s : Int) - k).toNat
    have hshift : 1 ≤ shift := by omega
    have hstep_pos : 0 < 10 ^ shift := pow10_pos shift
    have hbound := nearest_step_bound (shift := shift) hx
    have natAbs_sign : ∀ (n : Nat), (if 0 ≤ x then (n : Int) else -(n : Int)).natAbs = n := fun n => by
      by_cases hx0 : 0 ≤ x <;> simp [hx0]
    rcases hmode with rfl | rfl | rfl
    · -- tieAwayFromZero
      change (if 0 ≤ x then (((x.natAbs + 10 ^ shift / 2) / 10 ^ shift * 10 ^ shift : Nat) : Int)
          else -(((x.natAbs + 10 ^ shift / 2) / 10 ^ shift * 10 ^ shift : Nat) : Int)).natAbs < 10 ^ (d.p + 1)
      rw [natAbs_sign]; omega
    · -- tieToEven: quotient is ≤ `(x.natAbs + step/2) / step`
      let step := 10 ^ shift
      let q0 := x.natAbs / step
      let r := x.natAbs % step
      let q := if r > step / 2 then q0 + 1 else if r < step / 2 then q0
        else if q0 % 2 == 0 then q0 else q0 + 1
      change (if 0 ≤ x then ((q * step : Nat) : Int) else -((q * step : Nat) : Int)).natAbs < 10 ^ (d.p + 1)
      rw [natAbs_sign]
      have hqle : q ≤ (x.natAbs + step / 2) / step := by
        have hdiv : x.natAbs = q0 * step + r := by
          have := Nat.div_add_mod x.natAbs step; rw [Nat.mul_comm] at this; exact this.symm
        have hstep_even : 2 * (step / 2) = step := by
          have h10 : step = 10 ^ (shift - 1) * 10 := by
            show 10 ^ shift = _; conv => lhs; rw [show shift = (shift - 1) + 1 by omega, Nat.pow_succ]
          omega
        simp only [q]
        split
        · have : (q0 + 1) * step ≤ x.natAbs + step / 2 := by
            rw [hdiv, Nat.add_mul, Nat.one_mul]; omega
          exact (Nat.le_div_iff_mul_le hstep_pos).2 this
        · split
          · exact Nat.div_le_div_right (Nat.le_add_right _ _)
          · split
            · exact Nat.div_le_div_right (Nat.le_add_right _ _)
            · have : (q0 + 1) * step ≤ x.natAbs + step / 2 := by
                rw [hdiv, Nat.add_mul, Nat.one_mul]; omega
              exact (Nat.le_div_iff_mul_le hstep_pos).2 this
      have hmul : q * step ≤ ((x.natAbs + step / 2) / step) * step := Nat.mul_le_mul_right _ hqle
      exact Nat.lt_of_le_of_lt (Nat.le_trans hmul hbound) hpow
    · -- truncate
      change (x.tdiv (10 ^ shift : Nat) * (10 ^ shift : Nat)).natAbs < 10 ^ (d.p + 1)
      simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_tdiv]
      have : x.natAbs.div (10 ^ shift) * 10 ^ shift ≤ x.natAbs := Nat.div_mul_le_self _ _
      omega

/-- Under directional rounding (`CEILING`, `AWAY_FROM_ZERO`), `round`'s `P + 1`
precision fails even at `P = 1`: `round(1 : DECIMAL<1, 0>, -2) = 100` overflows
`DECIMAL<2, 0>`. -/
theorem round_ceiling_unsound :
    let d : DecimalTy := ⟨1, 0⟩
    d.wf = true ∧ d.admits 1 = true ∧ roundTy d = ⟨2, 0⟩ ∧
      roundDecimal .ceiling d 1 (-2) = 100 ∧
      (roundTy d).admits (roundDecimal .ceiling d 1 (-2)) = false := by
  decide

theorem round_awayFromZero_unsound :
    let d : DecimalTy := ⟨1, 0⟩
    d.wf = true ∧ d.admits 1 = true ∧ roundTy d = ⟨2, 0⟩ ∧
      roundDecimal .awayFromZero d 1 (-2) = 100 ∧
      (roundTy d).admits (roundDecimal .awayFromZero d 1 (-2)) = false := by
  decide

theorem round_floor_unsound :
    let d : DecimalTy := ⟨1, 0⟩
    d.wf = true ∧ d.admits (-1) = true ∧ roundTy d = ⟨2, 0⟩ ∧
      roundDecimal .floor d (-1) (-2) = -100 ∧
      (roundTy d).admits (roundDecimal .floor d (-1) (-2)) = false := by
  decide

/-- At `P = 38`, even nearest rounding (`TIE_TO_EVEN`, `TIE_AWAY_FROM_ZERO`)
overflows `DECIMAL<38, S>`, yet `round` declares no `overflow` option. -/
theorem round_nearest_overflows_38 :
    let d0 : DecimalTy := ⟨38, 0⟩
    let d38 : DecimalTy := ⟨38, 38⟩
    let x : Int := (10 ^ 38 : Nat) - 1
    d0.admits x = true ∧ roundTy d0 = ⟨38, 0⟩ ∧
      (roundTy d0).admits (roundDecimal .tieToEven d0 x (-1)) = false ∧
      d38.admits x = true ∧ roundTy d38 = ⟨38, 38⟩ ∧
      (roundTy d38).admits (roundDecimal .tieToEven d38 x 0) = false := by
  decide

/-! ## `bitwise_and`, `bitwise_or`, `bitwise_xor` -/

/-- Non-negative `bitwise_and` never overflows `DECIMAL<max(P1, P2), 0>`. -/
theorem bitwise_and_nonneg_sound {d1 d2 : DecimalTy} {x y : Int}
    (h1 : d1.wf = true) (h2 : d2.wf = true) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : d1.admits x = true) (hy : d2.admits y = true) :
    (bitwiseTy d1 d2).admits (bitwiseAnd x y) = true := by
  rw [DecimalTy.wf_iff] at h1 h2
  rw [DecimalTy.admits_iff] at hx hy ⊢
  have h10_38 : 10 ^ 38 < 2 ^ 127 := by decide
  have hx_lt : x.natAbs < 2 ^ 127 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le hx (pow10_mono h1.2.1)) h10_38
  have hy_lt : y.natAbs < 2 ^ 127 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le hy (pow10_mono h2.2.1)) h10_38
  have hbx : (BitVec.ofInt 128 x).toNat = x.natAbs := by
    rw [BitVec.toNat_ofInt]
    have hxeq : x = (x.natAbs : Int) := (Int.natAbs_of_nonneg hx0).symm
    rw [hxeq, ← Int.natCast_emod, Int.toNat_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  have hby : (BitVec.ofInt 128 y).toNat = y.natAbs := by
    rw [BitVec.toNat_ofInt]
    have hyeq : y = (y.natAbs : Int) := (Int.natAbs_of_nonneg hy0).symm
    rw [hyeq, ← Int.natCast_emod, Int.toNat_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  have hand_lt : ((BitVec.ofInt 128 x &&& BitVec.ofInt 128 y).toNat) ≤ x.natAbs := by
    rw [BitVec.toNat_and, hbx, hby]
    exact Nat.and_le_left
  have hsmall : 2 * (BitVec.ofInt 128 x &&& BitVec.ofInt 128 y).toNat < 2 ^ 128 := by
    have : 2 * 2 ^ 127 = 2 ^ 128 := by decide
    omega
  simp only [bitwiseAnd, BitVec.toInt_eq_toNat_cond, hsmall, ite_true, Int.natAbs_natCast, bitwiseTy]
  exact Nat.lt_of_le_of_lt hand_lt (Nat.lt_of_lt_of_le hx (pow10_mono (Nat.le_max_left _ _)))

/-- `bitwise_or` overflows `DECIMAL<max(P1, P2), 0>` even on non-negative
1-digit decimals (`8 | 7 = 15`), and at `P = 38` (`2^126 | (2^126 - 1) = 2^127 - 1`).
`functions_arithmetic_decimal.yaml` declares no `overflow` option. -/
theorem bitwise_or_unsound :
    let d1 : DecimalTy := ⟨1, 0⟩
    let d38 : DecimalTy := ⟨38, 0⟩
    let big : Int := (2 ^ 126 : Nat)
    d1.admits 8 = true ∧ d1.admits 7 = true ∧ bitwiseOr 8 7 = 15 ∧
      (bitwiseTy d1 d1).admits (bitwiseOr 8 7) = false ∧
      d38.admits big = true ∧ d38.admits (big - 1) = true ∧
      (bitwiseTy d38 d38).admits (bitwiseOr big (big - 1)) = false := by
  decide

/-- `bitwise_xor` overflows `DECIMAL<max(P1, P2), 0>` (`8 ^ 7 = 15`). -/
theorem bitwise_xor_unsound :
    let d1 : DecimalTy := ⟨1, 0⟩
    d1.admits 8 = true ∧ d1.admits 7 = true ∧ bitwiseXor 8 7 = 15 ∧
      (bitwiseTy d1 d1).admits (bitwiseXor 8 7) = false := by
  decide

/-- Two's-complement `bitwise_and` overflows `DECIMAL<max(P1, P2), 0>` on
negative decimals (`-9 & -8 = -16`), and at `P = 38`
(`-(2^126) - 1 & -(2^126) = -(2^127)`). -/
theorem bitwise_and_signed_unsound :
    let d1 : DecimalTy := ⟨1, 0⟩
    let d38 : DecimalTy := ⟨38, 0⟩
    let big : Int := (2 ^ 126 : Nat)
    d1.admits (-9) = true ∧ d1.admits (-8) = true ∧ bitwiseAnd (-9) (-8) = -16 ∧
      (bitwiseTy d1 d1).admits (bitwiseAnd (-9) (-8)) = false ∧
      d38.admits (-big - 1) = true ∧ d38.admits (-big) = true ∧
      (bitwiseTy d38 d38).admits (bitwiseAnd (-big - 1) (-big)) = false := by
  decide

/-! ## Spec test-case regression checks -/

-- `tests/cases/arithmetic_decimal/bitwise_and.test` and `bitwise_or.test`
example : bitwiseAnd (-127) (-10) = -128 := by decide
example : bitwiseOr (-127) (-10) = -9 := by decide
-- `tests/cases/rounding_decimal/ceil.test`
example : ceilDecimal ⟨3, 2⟩ 225 = 3 := by decide
example : ceilDecimal ⟨3, 1⟩ (-655) = -65 := by decide
example : ceilDecimal ⟨2, 1⟩ 99 = 10 := by decide
-- `tests/cases/rounding_decimal/round.test`
example : roundDecimal .tieToEven ⟨2, 1⟩ 20 2 = 20 := by decide
example : roundDecimal .tieToEven ⟨3, 2⟩ 275 1 = 280 := by decide
example : roundDecimal .tieToEven ⟨2, 1⟩ 20 (-2) = 0 := by decide
example : roundDecimal .tieToEven ⟨3, 0⟩ 123 (-2) = 100 := by decide
example : roundDecimal .tieToEven ⟨5, 1⟩ 87935 (-2) = 88000 := by decide

end Substrait.Decimal
