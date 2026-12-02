-- SPDX-License-Identifier: Apache-2.0
import SubstraitProofs.Lemmas

/-!
# Set operations: multiplicities

The "Set Operation Types" table of `logical_relations.md` defines each set
operation by how many copies of a record it returns, given `m` copies in the
primary input and `n₁ … nₖ` copies in the secondary inputs. Each theorem
below is that row of the table, proven for `setRows`. Records are compared
with structural equality, so `NULL` matches `NULL`.
-/

namespace Substrait

section Bag
variable {α : Type} [BEq α] [LawfulBEq α]

theorem mem_iff_count_pos {a : α} {l : List α} : a ∈ l ↔ 0 < l.count a := by
  rw [Nat.pos_iff_ne_zero, Ne, List.count_eq_zero, Classical.not_not]

theorem count_dedupFrom (a : α) : ∀ (seen l : List α),
    (dedupFrom seen l).count a = if a ∈ l ∧ a ∉ seen then 1 else 0
  | seen, [] => by simp [dedupFrom]
  | seen, x :: xs => by
      have ih₁ := count_dedupFrom a seen xs
      have ih₂ := count_dedupFrom a (x :: seen) xs
      by_cases hx : x ∈ seen
      · simp only [dedupFrom, hx, ite_true, ih₁]
        by_cases hax : a = x
        · subst hax; simp [hx]
        · simp [hax]
      · simp only [dedupFrom, hx, ite_false, List.count_cons, ih₂]
        by_cases hax : a = x
        · subst hax; simp [hx]
        · simp [hax, Ne.symm hax]

theorem count_dedup (a : α) (l : List α) : (dedup l).count a = if a ∈ l then 1 else 0 := by
  simp [dedup, count_dedupFrom]

@[simp] theorem mem_dedup {a : α} {l : List α} : a ∈ dedup l ↔ a ∈ l := by
  rw [mem_iff_count_pos, count_dedup]; split <;> simp_all

theorem count_bagInter (a : α) : ∀ (p s : List α),
    (bagInter p s).count a = min (p.count a) (s.count a)
  | [], s => by simp [bagInter]
  | x :: xs, s => by
      by_cases hx : x ∈ s
      · have ih := count_bagInter a xs (s.erase x)
        simp only [bagInter, hx, ite_true, List.count_cons, ih, List.count_erase]
        by_cases hax : x = a
        · subst hax
          have : 0 < s.count x := mem_iff_count_pos.1 hx
          simp; omega
        · simp [hax]
      · have ih := count_bagInter a xs s
        simp only [bagInter, hx, ite_false, List.count_cons, ih]
        by_cases hax : x = a
        · subst hax; simp [List.count_eq_zero.2 hx]
        · simp [hax]

theorem count_bagDiff (a : α) : ∀ (p s : List α), (bagDiff p s).count a = p.count a - s.count a
  | p, [] => by simp [bagDiff]
  | p, x :: xs => by
      have ih := count_bagDiff a (p.erase x) xs
      simp only [bagDiff, List.foldl_cons] at ih ⊢
      rw [ih, List.count_erase, List.count_cons]
      split <;> omega

theorem count_foldl_bagInter (a : α) : ∀ (ss : List (List α)) (p : List α),
    (ss.foldl bagInter p).count a = ss.foldl (fun m s => min m (s.count a)) (p.count a)
  | [], p => rfl
  | s :: ss, p => by simp [count_foldl_bagInter a ss, count_bagInter]

theorem foldl_min_pos {β : Type} (f : β → Nat) : ∀ (ss : List β) (m : Nat),
    0 < ss.foldl (fun m s => min m (f s)) m ↔ 0 < m ∧ ∀ s ∈ ss, 0 < f s
  | [], m => by simp
  | s :: ss, m => by
      simp only [List.foldl_cons, foldl_min_pos f ss, List.forall_mem_cons, Nat.lt_min, and_assoc]

theorem count_flatten_eq_zero {a : α} {ss : List (List α)} :
    (ss.map (·.count a)).sum = 0 ↔ ∀ s ∈ ss, a ∉ s := by
  rw [← List.count_flatten, List.count_eq_zero, List.mem_flatten]
  simp

end Bag

variable (p : List Row) (ss : List (List Row)) (x : Row)

theorem count_unionAll :
    (setRows .unionAll p ss).count x = p.count x + (ss.map (·.count x)).sum := by
  simp [setRows, List.count_append, List.count_flatten]

theorem count_minusPrimaryAll :
    (setRows .minusPrimaryAll p ss).count x = p.count x - (ss.map (·.count x)).sum := by
  simp [setRows, count_bagDiff, List.count_flatten]

theorem count_intersectionMultisetAll :
    (setRows .intersectionMultisetAll p ss).count x =
      ss.foldl (fun m s => min m (s.count x)) (p.count x) := by
  simp [setRows, count_foldl_bagInter]

theorem count_unionDistinct :
    (setRows .unionDistinct p ss).count x = if x ∈ p ∨ ∃ s ∈ ss, x ∈ s then 1 else 0 := by
  simp [setRows, count_dedup, List.mem_flatten]

theorem count_minusPrimary :
    (setRows .minusPrimary p ss).count x = if x ∈ p ∧ ∀ s ∈ ss, x ∉ s then 1 else 0 := by
  simp [setRows, count_dedup, List.mem_filter]

theorem count_minusMultiset :
    (setRows .minusMultiset p ss).count x = if ∀ s ∈ ss, x ∈ s then 0 else p.count x := by
  simp only [setRows]
  split
  · rename_i h
    rw [List.count_eq_zero, List.mem_filter]
    rintro ⟨_, hx⟩
    simp only [Bool.not_eq_true', List.all_eq_false] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    exact hxs (decide_eq_true (h s hs))
  · rename_i h
    exact List.count_filter (by simpa using h)

theorem count_intersectionPrimary :
    (setRows .intersectionPrimary p ss).count x = if x ∈ p ∧ ∃ s ∈ ss, x ∈ s then 1 else 0 := by
  simp [setRows, count_dedup, List.mem_filter]

theorem count_intersectionMultiset :
    (setRows .intersectionMultiset p ss).count x = if x ∈ p ∧ ∀ s ∈ ss, x ∈ s then 1 else 0 := by
  simp [setRows, count_dedup, List.mem_filter]

/-! ## Where output records come from

Used by the schema soundness proof to justify the output nullability. -/

variable {p ss x}

theorem mem_setRows_primary {op : SetOp} (hop : op = .minusPrimary ∨ op = .minusPrimaryAll ∨
    op = .minusMultiset ∨ op = .intersectionPrimary ∨ op = .intersectionMultiset ∨
    op = .intersectionMultisetAll) (h : x ∈ setRows op p ss) : x ∈ p := by
  rw [mem_iff_count_pos] at h ⊢
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [count_minusPrimary] at h; split at h <;> simp_all [List.count_pos_iff]
  · rw [count_minusPrimaryAll] at h; omega
  · rw [count_minusMultiset] at h; split at h <;> simp_all
  · rw [count_intersectionPrimary] at h; split at h <;> simp_all [List.count_pos_iff]
  · rw [count_intersectionMultiset] at h; split at h <;> simp_all [List.count_pos_iff]
  · rw [count_intersectionMultisetAll, foldl_min_pos] at h; exact h.1

theorem mem_intersectionPrimary (h : x ∈ setRows .intersectionPrimary p ss) : ∃ s ∈ ss, x ∈ s := by
  rw [mem_iff_count_pos, count_intersectionPrimary] at h
  split at h <;> simp_all

theorem mem_intersectionMultiset {op : SetOp}
    (hop : op = .intersectionMultiset ∨ op = .intersectionMultisetAll) (h : x ∈ setRows op p ss) :
    ∀ s ∈ ss, x ∈ s := by
  rw [mem_iff_count_pos] at h
  rcases hop with rfl | rfl
  · rw [count_intersectionMultiset] at h; split at h <;> simp_all
  · rw [count_intersectionMultisetAll, foldl_min_pos] at h
    exact fun s hs => mem_iff_count_pos.2 (h.2 s hs)

theorem mem_union {op : SetOp} (hop : op = .unionDistinct ∨ op = .unionAll)
    (h : x ∈ setRows op p ss) : x ∈ p ∨ ∃ s ∈ ss, x ∈ s := by
  rcases hop with rfl | rfl
  · rw [mem_iff_count_pos, count_unionDistinct] at h; split at h <;> simp_all
  · simpa [setRows, List.mem_flatten] using h

end Substrait
