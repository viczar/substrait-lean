-- SPDX-License-Identifier: Apache-2.0
import Substrait.Decomposable

/-!
# Aggregate decomposability proofs

Algebraic classification of `decomposable: MANY` aggregates under Substrait's
`overflow: [SILENT, SATURATE, ERROR]` options:

* **Impossibility (global reading):** by the pigeonhole principle, **no**
  finite intermediate type `Fin N` (in particular `i64`, `i64?`,
  `DECIMAL?<38, S>`, or `STRUCT<i64, i64>`) can decompose exact-clamped signed
  `sum` (`SATURATE`), exact-checked signed `sum` (`ERROR`), or exact `avg`.
* **Order & partition dependence (sequential reading):** folding `SATURATE` or
  `ERROR` step-by-step breaks both permutation-invariance (contradicting
  `ordered: false` / multiset semantics) and associativity (contradicting
  `decomposable: MANY`), for both `sum` and `product`.
* **`avg` intermediate overflow:** `avg([i64Max, i64Max]) = i64Max` fits in
  `i64`, yet `STRUCT<i64, i64>` overflows on 2 rows (`SILENT` gives `-1`,
  `SATURATE` gives `i64Max / 2`, `ERROR` fails).
* **What *does* decompose:**
  - signed `sum` / `sum0` under `overflow: SILENT` (wrapping `BitVec 64`);
  - non-negative sums (`unsigned_integers.yaml:sum` and `count`) under **all
    three** modes (`SILENT`, `SATURATE`, `ERROR`);
  - `any_value` via `intermediate: any1?` with `Option.orElse`, valid under
    both `ignore_nulls: TRUE` and `ignore_nulls: FALSE`.
-/

namespace Substrait.Decomposable

/-! ## Pigeonhole principle (Lean core, no dependencies) -/

/-- Any map `Nat → Fin N` collides on `0 .. N`. -/
theorem pigeonhole : ∀ (N : Nat) (f : Nat → Fin N), ∃ j k : Nat, j < k ∧ k ≤ N ∧ f j = f k
  | 0, f => nomatch (f 0)
  | N + 1, f => by
      by_cases hhit : ∃ j, j ≤ N ∧ f j = f (N + 1)
      · obtain ⟨j, hj, heq⟩ := hhit
        exact ⟨j, N + 1, by omega, Nat.le_refl _, heq⟩
      · have hne : ∀ j, j ≤ N → f j ≠ f (N + 1) := fun j hj heq => hhit ⟨j, hj, heq⟩
        let top := (f (N + 1)).val
        let g : Nat → Fin N := fun i =>
          if hi : i ≤ N then
            let v := (f i).val
            if hlt : v < top then ⟨v, by omega⟩
            else ⟨v - 1, by
              have hneq : v ≠ top := fun heq => hne i hi (Fin.ext heq)
              have := (f i).isLt
              omega⟩
          else ⟨0, by
            cases N with
            | zero =>
              have h0 := (f 0).isLt
              have h1 := (f 1).isLt
              exact absurd (Fin.ext (by omega) : f 0 = f 1) (hne 0 (Nat.le_refl 0))
            | succ _ => exact Nat.zero_lt_succ _⟩
        obtain ⟨j, k, hjk, hk, hge⟩ := pigeonhole N g
        refine ⟨j, k, hjk, by omega, ?_⟩
        have hj : j ≤ N := by omega
        have h1 : (g j).val = (g k).val := congrArg Fin.val hge
        have hnj : (f j).val ≠ top := fun heq => hne j hj (Fin.ext heq)
        have hnk : (f k).val ≠ top := fun heq => hne k hk (Fin.ext heq)
        simp only [g, hj, hk, dite_true] at h1
        apply Fin.ext
        split at h1 <;> split at h1 <;> simp at h1 <;> omega

theorem sum_replicate_int (n : Nat) (c : Int) : (List.replicate n c).sum = (n : Int) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [List.replicate_succ, List.sum_cons, ih]
      have : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul, Int.add_comm]

/-! ## Impossibility for finite intermediates (global reading) -/

/-- **No finite intermediate type `Fin N` can decompose exact-clamped signed
`sum`** (`overflow: SATURATE`), for any bound `M ≥ 1` (e.g. `i64` or
`DECIMAL<38, S>`). Even inputs in `{-1, 1}` witness the impossibility. -/
theorem exactClampSum_not_decomposable (N : Nat) {M : Int} (hM : 1 ≤ M) :
    ¬ ∃ D : Decomp Int Int (Fin N), D.Implements (exactClampSum M) := by
  rintro ⟨D, _, hmerge⟩
  obtain ⟨j, k, hjk, _, heq⟩ := pigeonhole N (fun n => D.init (List.replicate n 1))
  let ys := List.replicate j (-1)
  have h1 := hmerge (List.replicate j 1) ys
  have h2 := hmerge (List.replicate k 1) ys
  rw [heq] at h1
  have hspec : exactClampSum M (List.replicate j 1 ++ ys) =
      exactClampSum M (List.replicate k 1 ++ ys) := h1.symm.trans h2
  simp only [exactClampSum, clamp, List.sum_append, ys, sum_replicate_int] at hspec
  omega

/-- **No finite intermediate type `Fin N` can decompose exact-checked signed
`sum`** (`overflow: ERROR`), for any bound `M ≥ 1`. -/
theorem exactErrSum_not_decomposable (N : Nat) {M : Int} (hM : 1 ≤ M) :
    ¬ ∃ D : Decomp Int (Option Int) (Fin N), D.Implements (exactErrSum M) := by
  rintro ⟨D, _, hmerge⟩
  obtain ⟨j, k, hjk, _, heq⟩ := pigeonhole N (fun n => D.init (List.replicate n 1))
  let ys := List.replicate j (-1)
  have h1 := hmerge (List.replicate j 1) ys
  have h2 := hmerge (List.replicate k 1) ys
  rw [heq] at h1
  have hspec : exactErrSum M (List.replicate j 1 ++ ys) =
      exactErrSum M (List.replicate k 1 ++ ys) := h1.symm.trans h2
  simp only [exactErrSum, List.sum_append, ys, sum_replicate_int] at hspec
  have hlj : (j : Int) * 1 + (j : Int) * (-1) = 0 := by omega
  rw [hlj] at hspec
  have h0 : -M ≤ 0 ∧ (0 : Int) ≤ M := by omega
  split at hspec
  · split at hspec
    · injection hspec with he; omega
    · cases hspec
  · exact absurd h0 ‹_›

/-- **No finite intermediate type `Fin N` can decompose exact `avg`** (even just
recovering the sign of the average on `{-1, 1}` inputs). -/
theorem exactAvgSign_not_decomposable (N : Nat) :
    ¬ ∃ D : Decomp Int (Option Int) (Fin N), D.Implements exactAvgSign := by
  rintro ⟨D, _, hmerge⟩
  obtain ⟨j, k, hjk, _, heq⟩ := pigeonhole N (fun n => D.init (List.replicate (n + 1) 1))
  let ys := List.replicate (j + 1) (-1)
  have h1 := hmerge (List.replicate (j + 1) 1) ys
  have h2 := hmerge (List.replicate (k + 1) 1) ys
  rw [heq] at h1
  have hspec : exactAvgSign (List.replicate (j + 1) 1 ++ ys) =
      exactAvgSign (List.replicate (k + 1) 1 ++ ys) := h1.symm.trans h2
  simp [exactAvgSign, ys] at hspec
  omega

/-- `avg([i64Max, i64Max])` has true average `i64Max` (fits in `i64`), yet
the declared intermediate `STRUCT<i64, i64>` overflows on 2 rows: wrapping
gives `-1`, saturating gives half the average, and `ERROR` fails. -/
theorem avg_i64_intermediate_overflows :
    Int.inBits 64 i64Max = true ∧
    Int.inBits 64 (i64Max + i64Max) = false ∧
    Int.tdiv (BitVec.ofInt 64 (i64Max + i64Max)).toInt 2 = -1 ∧
    Int.tdiv (satAdd64 i64Max i64Max) 2 = 4611686018427387903 ∧
    errAdd64 i64Max i64Max = none := by
  decide

/-! ## Order and partition dependence (sequential reading) -/

/-- Saturating `i64` addition is not associative. -/
theorem satAdd64_not_assoc :
    satAdd64 (satAdd64 i64Max 1) (-1) = i64Max - 1 ∧
    satAdd64 i64Max (satAdd64 1 (-1)) = i64Max := by
  decide

/-- Sequential saturating `sum` depends on input order, contradicting
multiset (`ordered: false`) aggregate semantics. -/
theorem satFold_not_perm_invariant :
    ([i64Max, 1, -1] : List Int).Perm [1, -1, i64Max] ∧
    satFoldSum [i64Max, 1, -1] ≠ satFoldSum [1, -1, i64Max] := by
  refine ⟨?_, by decide⟩
  exact (List.Perm.swap _ _ _).trans (List.Perm.cons 1 (List.Perm.swap _ _ _))

/-- Sequential checked `sum` (`overflow: ERROR`) depends on input order and on
how rows are partitioned across `INITIAL_TO_INTERMEDIATE` workers. -/
theorem errFold_not_perm_invariant :
    ([i64Max, 1, -1] : List Int).Perm [1, -1, i64Max] ∧
    errFoldSum [i64Max, 1, -1] = none ∧
    errFoldSum [1, -1, i64Max] = some i64Max := by
  refine ⟨?_, by decide, by decide⟩
  exact (List.Perm.swap _ _ _).trans (List.Perm.cons 1 (List.Perm.swap _ _ _))

theorem errFold_not_decomposable :
    ((errFoldSum [i64Max, 1]).bind fun a => (errFoldSum [-1]).bind (errAdd64 a)) = none ∧
    ((errFoldSum [i64Max]).bind fun a => (errFoldSum [1, -1]).bind (errAdd64 a)) = some i64Max := by
  decide

/-- Saturating `i64` multiplication is not associative (breaks `product` with
`overflow: SATURATE`). -/
theorem satMul64_not_assoc :
    satMul64 (satMul64 i64Max 2) (-1) = -i64Max ∧
    satMul64 i64Max (satMul64 2 (-1)) = i64Min ∧
    -i64Max ≠ i64Min := by
  decide

/-- Checked `product` (`overflow: ERROR`) depends on partitioning. -/
theorem errProd_not_decomposable :
    ((errFoldProd [i64Max, 2]).bind fun a => (errFoldProd [0]).bind (errMul64 a)) = none ∧
    ((errFoldProd [i64Max]).bind fun a => (errFoldProd [2, 0]).bind (errMul64 a)) = some 0 := by
  decide

/-! ## Positive classification: what *does* satisfy `decomposable: MANY` -/

/-- Signed `sum` / `sum0` under `overflow: SILENT` (wrapping `BitVec 64`) IS
decomposable and permutation-invariant. -/
theorem bv64_zero_add (a : BitVec 64) : 0 + a = a := BitVec.zero_add a

theorem wrapSum64_shift : ∀ (xs : List Int) (acc : BitVec 64),
    xs.foldl (fun a y => a + BitVec.ofInt 64 y) acc = acc + wrapSum64 xs
  | [], acc => by simp [wrapSum64]
  | x :: xs, acc => by
      simp only [wrapSum64, List.foldl_cons, bv64_zero_add]
      rw [wrapSum64_shift xs (acc + BitVec.ofInt 64 x), wrapSum64_shift xs (BitVec.ofInt 64 x),
        BitVec.add_assoc]

theorem wrapSum64_append (xs ys : List Int) :
    wrapSum64 (xs ++ ys) = wrapSum64 xs + wrapSum64 ys := by
  simp only [wrapSum64, List.foldl_append]
  exact wrapSum64_shift ys (wrapSum64 xs)

theorem wrapSum64_perm {xs ys : List Int} (h : xs.Perm ys) : wrapSum64 xs = wrapSum64 ys := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
      simp only [wrapSum64, List.foldl_cons, bv64_zero_add]
      rw [wrapSum64_shift _ (BitVec.ofInt 64 x), wrapSum64_shift _ (BitVec.ofInt 64 x), ih]
  | swap x y l =>
      simp only [wrapSum64, List.foldl_cons, bv64_zero_add]
      rw [BitVec.add_comm (BitVec.ofInt 64 y) (BitVec.ofInt 64 x)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem wrapSum64_decomp :
    (⟨wrapSum64, (· + ·), id⟩ : Decomp Int (BitVec 64) (BitVec 64)).Implements wrapSum64 :=
  ⟨fun _ => rfl, fun xs ys => (wrapSum64_append xs ys).symm⟩

/-- Non-negative saturating sum (`unsigned_integers.yaml:sum`, `count`) IS
decomposable into `Fin (M + 1)` and permutation-invariant. -/
theorem natSatSum_decomp (M : Nat) :
    let D : Decomp Nat Nat (Fin (M + 1)) :=
      ⟨fun xs => ⟨natSatSum M xs, by simp [natSatSum]; omega⟩,
       fun a b => ⟨natSatAdd M a.val b.val, by simp [natSatAdd]; omega⟩,
       Fin.val⟩
    D.Implements (natSatSum M) := by
  refine ⟨fun _ => rfl, fun xs ys => ?_⟩
  simp only [natSatAdd, natSatSum, List.sum_append]
  omega

theorem perm_sum_nat {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem natSatSum_perm (M : Nat) {xs ys : List Nat} (h : xs.Perm ys) :
    natSatSum M xs = natSatSum M ys := by
  simp only [natSatSum, perm_sum_nat h]
/-- Non-negative checked sum (`unsigned_integers.yaml:sum`, `count` with
`overflow: ERROR`) IS decomposable into `Option (Fin (M + 1))` and
permutation-invariant. -/
theorem natErrSum_decomp (M : Nat) :
    let D : Decomp Nat (Option Nat) (Option (Fin (M + 1))) :=
      ⟨fun xs => if h : xs.sum ≤ M then some ⟨xs.sum, by omega⟩ else none,
       fun a b => match a, b with
         | some x, some y => if h : x.val + y.val ≤ M then some ⟨x.val + y.val, by omega⟩ else none
         | _, _ => none,
       Option.map Fin.val⟩
    D.Implements (natErrSum M) := by
  refine ⟨fun xs => ?_, fun xs ys => ?_⟩
  · simp only [natErrSum]
    split <;> simp
  · simp only [natErrSum, List.sum_append]
    by_cases hx : xs.sum ≤ M <;> by_cases hy : ys.sum ≤ M <;>
      simp only [hx, hy, dite_true, dite_false]
    · by_cases hxy : xs.sum + ys.sum ≤ M <;> simp [hxy]
    · have hnot : ¬ (xs.sum + ys.sum ≤ M) := by omega
      simp [hnot]
    · have hnot : ¬ (xs.sum + ys.sum ≤ M) := by omega
      simp [hnot]
    · have hnot : ¬ (xs.sum + ys.sum ≤ M) := by omega
      simp [hnot]

theorem natErrSum_perm (M : Nat) {xs ys : List Nat} (h : xs.Perm ys) :
    natErrSum M xs = natErrSum M ys := by
  simp only [natErrSum, perm_sum_nat h]

/-! ## `any_value` decomposability (`functions_aggregate_generic.yaml`) -/

theorem anyValueInit_eq_none {α : Type} : ∀ {xs : List (Option α)},
    anyValueInit xs = none ↔ ∀ x ∈ xs, x = none
  | [] => by simp [anyValueInit]
  | none :: rest => by simp [anyValueInit, anyValueInit_eq_none]
  | some v :: rest => by simp [anyValueInit]

theorem anyValueInit_mem {α : Type} : ∀ {xs : List (Option α)} {v : α},
    anyValueInit xs = some v → some v ∈ xs
  | [], _, h => by simp [anyValueInit] at h
  | none :: rest, v, h => List.mem_cons_of_mem _ (anyValueInit_mem h)
  | some u :: _, v, h => by simp [anyValueInit] at h; subst h; simp

theorem anyValueInit_append {α : Type} : ∀ (xs ys : List (Option α)),
    anyValueInit (xs ++ ys) = anyValueMerge (anyValueInit xs) (anyValueInit ys)
  | [], ys => by simp [anyValueInit, anyValueMerge]
  | none :: xs, ys => by simp [anyValueInit, anyValueInit_append xs ys]
  | some v :: _, _ => by simp [anyValueInit, anyValueMerge]

/-- `any_value` is faithfully decomposable through `intermediate: any1?`
(`Option α`): on an empty group it returns `none`; on any non-empty group, the
merged result is an element of the group (and is non-null whenever any element
is non-null, satisfying both `ignore_nulls: TRUE` and `ignore_nulls: FALSE`). -/
theorem anyValue_decomposable {α : Type} :
    (⟨anyValueInit, anyValueMerge, id⟩ : Decomp (Option α) (Option α) (Option α)).Implements
      anyValueInit ∧
    (∀ xs : List (Option α), xs ≠ [] → anyValueInit xs ∈ xs) := by
  refine ⟨⟨fun _ => rfl, fun xs ys => (anyValueInit_append xs ys).symm⟩, fun xs hne => ?_⟩
  cases h : anyValueInit xs with
  | some v => exact anyValueInit_mem h
  | none =>
      cases xs with
      | nil => exact absurd rfl hne
      | cons x rest =>
          have hx := (anyValueInit_eq_none.1 h) x (by simp)
          subst hx; simp

end Substrait.Decomposable
