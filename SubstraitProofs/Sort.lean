-- SPDX-License-Identifier: Apache-2.0
import SubstraitProofs.Lemmas

/-!
# Sort correctness

`SortRel` returns a permutation of its input in which consecutive records
are ordered by the sort fields (lexicographically, honouring each field's
direction and null placement).
-/

namespace Substrait

section Generic
variable {α : Type} (le : α → α → Bool)

/-- Adjacent records are ordered. -/
def Sorted : List α → Prop
  | a :: b :: l => le a b = true ∧ Sorted (b :: l)
  | _ => True

theorem insertSorted_perm (x : α) : ∀ l : List α, (insertSorted le x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
      simp only [insertSorted]
      split
      · exact List.Perm.refl _
      · exact ((insertSorted_perm x ys).cons y).trans (List.Perm.swap x y ys)

theorem insertionSort_perm : ∀ l : List α, (insertionSort le l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insertSorted_perm le x _).trans ((insertionSort_perm xs).cons x)

theorem sorted_cons {a : α} {l : List α} :
    Sorted le (a :: l) ↔ (∀ b, l.head? = some b → le a b = true) ∧ Sorted le l := by
  cases l <;> simp [Sorted]

theorem head?_insertSorted (x : α) : ∀ l : List α,
    (insertSorted le x l).head? = some x ∨ (insertSorted le x l).head? = l.head?
  | [] => by simp [insertSorted]
  | y :: ys => by simp only [insertSorted]; split <;> simp

variable {le}

/-- Insertion keeps a list sorted, given only that `le` is total. -/
theorem sorted_insertSorted (htotal : ∀ a b, (le a b || le b a) = true) (x : α) :
    ∀ {l : List α}, Sorted le l → Sorted le (insertSorted le x l)
  | [], _ => by simp [insertSorted, Sorted]
  | y :: ys, h => by
      simp only [insertSorted]
      split
      · rename_i hxy; exact ⟨hxy, h⟩
      · rename_i hxy
        have hyx : le y x = true := by have := htotal x y; simp_all
        rw [sorted_cons] at h ⊢
        refine ⟨fun b hb => ?_, sorted_insertSorted htotal x h.2⟩
        rcases head?_insertSorted le x ys with he | he <;> rw [he] at hb
        · cases hb; exact hyx
        · exact h.1 b hb

theorem sorted_insertionSort (htotal : ∀ a b, (le a b || le b a) = true) :
    ∀ l : List α, Sorted le (insertionSort le l)
  | [] => trivial
  | x :: xs => sorted_insertSorted htotal x (sorted_insertionSort htotal xs)

theorem sorted_map {β : Type} {R : β → β → Bool} (f : α → β) :
    ∀ {l : List α}, Sorted (fun a b => R (f a) (f b)) l → Sorted R (l.map f)
  | [], _ | [_], _ => trivial
  | _ :: _ :: _, h => ⟨h.1, sorted_map f h.2⟩

theorem sorted_mono {R R' : α → α → Bool} (hR : ∀ a b, R a b = true → R' a b = true) :
    ∀ {l : List α}, Sorted R l → Sorted R' l
  | [], _ | [_], _ => trivial
  | _ :: _ :: _, h => ⟨hR _ _ h.1, sorted_mono hR h.2⟩

/-- Monotonicity restricted to the elements of the list. -/
theorem sorted_mono_mem {R R' : α → α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, R a b = true → R' a b = true) → Sorted R l → Sorted R' l
  | [], _, _ | [_], _, _ => trivial
  | a :: b :: l, hR, h =>
      ⟨hR a (by simp) b (by simp) h.1,
        sorted_mono_mem (fun x hx y hy => hR x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) h.2⟩

end Generic

/-! ## Totality of the sort order -/

theorem valueLe_total (a b : Value) : (valueLe a b || valueLe b a) = true := by
  cases a <;> cases b <;> simp [valueLe, Value.kind]
  all_goals first
    | omega
    | exact Int.le_total _ _
    | exact Std.le_total
    | (rename_i x y; cases x <;> cases y <;> decide)

theorem keyLe_total (d : SortDirection) (a b : Value) : (keyLe d a b || keyLe d b a) = true := by
  cases a <;> cases b <;> simp only [keyLe] <;> (try cases d.nullsFirst) <;> (try cases d.ascending) <;>
    simp [valueLe_total, Bool.or_comm]

theorem lexLe_total : ∀ (ds : List SortDirection) (a b : List Value),
    (lexLe ds a b || lexLe ds b a) = true
  | d :: ds, x :: xs, y :: ys => by
      simp only [lexLe]
      have := keyLe_total d x y
      by_cases h₁ : keyLe d x y <;> by_cases h₂ : keyLe d y x <;> simp_all [lexLe_total ds xs ys]
  | [], _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by simp [lexLe]

/-! ## `SortRel` -/

/-- The sort keys of a record. -/
def sortKey (sorts : List SortField) (r : Row) : Option (List Value) :=
  sorts.mapM fun f : SortField => f.expr.eval r

/-- Record order induced by the sort fields. -/
def rowLe (sorts : List SortField) (x y : Row) : Bool :=
  match sortKey sorts x, sortKey sorts y with
  | some a, some b => lexLe (sorts.map (·.direction)) a b
  | _, _ => true

theorem sortKeys_mem {sorts : List SortField} {rows : List Row} {keyed : List (List Value × Row)}
    (h : sortKeys sorts rows = some keyed) : ∀ e ∈ keyed, e.2 ∈ rows ∧ sortKey sorts e.2 = some e.1 := by
  intro e he
  obtain ⟨r, hr, hre⟩ := mapM_mem h e he
  simp only [Option.map_eq_some_iff] at hre
  obtain ⟨k, hk, rfl⟩ := hre
  exact ⟨hr, hk⟩

theorem sortRows_perm {sorts : List SortField} {rows out : List Row} (h : sortRows sorts rows = some out) :
    out.Perm rows := by
  simp only [sortRows, Option.map_eq_some_iff] at h
  obtain ⟨keyed, hk, rfl⟩ := h
  have hlen := mapM_length hk
  refine ((insertionSort_perm _ keyed).map _).trans ?_
  -- `keyed` is `rows` paired with their keys
  have : keyed.map (·.2) = rows := by
    apply List.ext_getElem (by simp [hlen])
    intro i h₁ h₂
    have hz := mapM_zip hk (rows[i], keyed[i]'(by simpa [hlen] using h₂))
      (List.mem_iff_getElem.2 ⟨i, by simp [hlen, h₂], by simp⟩)
    simp only [Option.map_eq_some_iff] at hz
    obtain ⟨k, _, he⟩ := hz
    simp [← he]
  rw [this]

theorem sortRows_sorted {sorts : List SortField} {rows out : List Row} (h : sortRows sorts rows = some out) :
    Sorted (rowLe sorts) out := by
  simp only [sortRows, Option.map_eq_some_iff] at h
  obtain ⟨keyed, hk, rfl⟩ := h
  apply sorted_map
  have hmem := sortKeys_mem hk
  refine sorted_mono_mem (fun a ha b hb hab => ?_) (sorted_insertionSort (fun a b => lexLe_total _ _ _) keyed)
  have ha' := (hmem a ((insertionSort_perm _ keyed).mem_iff.1 ha)).2
  have hb' := (hmem b ((insertionSort_perm _ keyed).mem_iff.1 hb)).2
  simp [rowLe, ha', hb', hab]

/-- `SortRel` (direct output) returns its input, reordered by the sort fields. -/
theorem sort_eval {input : Rel} {sorts : List SortField} {out : List Row}
    (h : (Rel.sort input sorts).eval = some out) :
    ∃ rows, input.eval = some rows ∧ out.Perm rows ∧ Sorted (rowLe sorts) out := by
  simp only [Rel.eval, Option.bind_eq_some_iff] at h
  obtain ⟨sorted, ⟨rows, hin, hs⟩, he⟩ := h
  have : out = sorted := by simpa using he.symm
  subst this
  exact ⟨rows, hin, sortRows_perm hs, sortRows_sorted hs⟩

end Substrait
