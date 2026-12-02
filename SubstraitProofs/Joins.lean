-- SPDX-License-Identifier: Apache-2.0
import SubstraitProofs.Soundness

/-!
# Join properties

Behavioural guarantees of the join types in `logical_relations.md`, stated
for the direct output of `JoinRel` (no post-join filter, no emit).
-/

namespace Substrait

theorem probe_fst {c : Expr} {mk : Row → Row → Row} {inner : List Row} :
    ∀ {outer : List Row} {P : Probe}, probe c mk outer inner = some P → P.map (·.1) = outer
  | [], P, h => by simp [probe] at h; simp [← h]
  | o :: outer, P, h => by
      obtain ⟨g, gs, hg, hgs, rfl⟩ := mapM_cons_eq_some.1 h
      simp only [Option.map_eq_some_iff] at hg
      obtain ⟨_, _, rfl⟩ := hg
      simp [probe_fst (outer := outer) hgs]

/-- Unfold a join with valid inputs to its probe. -/
theorem join_probe {l r : Rel} {c : Expr} {t : JoinType} {out : List Row}
    (h : (Rel.join l r c none t).eval = some out) :
    ∃ ls rs a b, l.eval = some ls ∧ r.eval = some rs ∧ l.schema = some a ∧ r.schema = some b ∧
      joinRows t c a.length b.length ls rs = some out := by
  cases hl : l.eval <;> cases hr : r.eval <;> cases ha : l.schema <;> cases hb : r.schema <;>
    simp [Rel.eval, hl, hr, ha, hb] at h
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, h⟩

/-- Left semi and left anti join partition the left input. -/
theorem semi_anti_partition {l r : Rel} {c : Expr} {semi anti ls : List Row}
    (hs : (Rel.join l r c none .leftSemi).eval = some semi)
    (ha : (Rel.join l r c none .leftAnti).eval = some anti) (hl : l.eval = some ls) :
    (semi ++ anti).Perm ls := by
  obtain ⟨ls₁, rs, a, b, hl₁, hr, hla, hrb, hs⟩ := join_probe hs
  obtain ⟨ls₂, rs₂, a₂, b₂, hl₂, hr₂, hla₂, hrb₂, ha⟩ := join_probe ha
  simp only [hl₁, Option.some.injEq] at hl; subst hl
  simp only [hl₂, Option.some.injEq] at hl₁; subst hl₁
  simp only [hr₂, Option.some.injEq] at hr; subst hr
  simp only [joinRows, Option.map_eq_some_iff] at hs ha
  obtain ⟨P, hP, rfl⟩ := hs
  obtain ⟨P', hP', rfl⟩ := ha
  rw [hP] at hP'; cases hP'
  rw [← probe_fst hP, semiRows, antiRows, ← List.map_append]
  have := List.filter_append_perm (fun g : Row × List (Row × Value) => !(hits g.2).isEmpty) P
  simp only [Bool.not_not] at this
  exact this.map _

/-- Every left record appears (as the left part of some output record) in a left join. -/
theorem left_join_preserves {l r : Rel} {a : Schema} {c : Expr} {ls out : List Row}
    (hla : l.schema = some a) (hl : l.eval = some ls) (h : (Rel.join l r c none .left).eval = some out) :
    ∀ o ∈ ls, ∃ x ∈ out, x.take a.length = o := by
  obtain ⟨ls', rs, a', b, hl', _, hla', _, h⟩ := join_probe h
  rw [hl] at hl'; cases hl'
  rw [hla] at hla'; cases hla'
  simp only [joinRows, Option.map_eq_some_iff] at h
  obtain ⟨P, hP, rfl⟩ := h
  have hls := Rel.eval_sound l hla hl
  intro o ho
  rw [← probe_fst hP, List.mem_map] at ho
  obtain ⟨g, hg, rfl⟩ := ho
  have hlen := checkRow_length (hls g.1 ((probe_mem hP g hg).1))
  simp only [preservedRows, List.mem_flatMap]
  cases hh : hits g.2 with
  | nil => exact ⟨lr g.1 (nullRow b.length), ⟨g, hg, by simp [hh]⟩, List.take_left' hlen⟩
  | cons i is => exact ⟨lr g.1 i, ⟨g, hg, by simp [hh]⟩, List.take_left' hlen⟩

theorem length_le_flatMap {α β : Type} {f : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, 1 ≤ (f x).length) → l.length ≤ (l.flatMap f).length
  | [], _ => by simp
  | x :: l, h => by
      have ih := length_le_flatMap (f := f) (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
      have hx := h x (by simp)
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      omega

theorem preservedRows_length_ge {mk : Row → Row → Row} {w : Nat} (P : Probe) :
    P.length ≤ (preservedRows mk w P).length :=
  length_le_flatMap fun g _ => by
    split
    · simp
    · rename_i hne
      cases h : hits g.2 with
      | nil => exact absurd h hne
      | cons => simp

theorem matchedRows_length_le {mk : Row → Row → Row} {n : Nat} :
    ∀ {P : Probe}, (∀ g ∈ P, g.2.length = n) → (matchedRows mk P).length ≤ P.length * n
  | [], _ => by simp [matchedRows]
  | g :: P, hlen => by
      have ih := matchedRows_length_le (mk := mk) fun g' hg' => hlen g' (List.mem_cons_of_mem _ hg')
      have hg : (hits g.2).length ≤ n := by
        rw [← hlen g (by simp)]
        simp only [hits, List.length_map]
        exact List.length_filter_le _ _
      simp only [matchedRows, List.flatMap_cons, List.length_append, List.length_map,
        List.length_cons, Nat.succ_mul] at ih ⊢
      omega

/-- A left join returns at least as many records as its left input. -/
theorem left_join_length {l r : Rel} {c : Expr} {ls out : List Row} (hl : l.eval = some ls)
    (h : (Rel.join l r c none .left).eval = some out) : ls.length ≤ out.length := by
  obtain ⟨ls', rs, a, b, hl', _, _, _, h⟩ := join_probe h
  rw [hl] at hl'; cases hl'
  simp only [joinRows, Option.map_eq_some_iff] at h
  obtain ⟨P, hP, rfl⟩ := h
  rw [← probe_fst hP, List.length_map]
  exact preservedRows_length_ge P

/-- A left single join returns exactly one record per left record (or fails). -/
theorem leftSingle_length {l r : Rel} {c : Expr} {ls out : List Row} (hl : l.eval = some ls)
    (h : (Rel.join l r c none .leftSingle).eval = some out) : out.length = ls.length := by
  obtain ⟨ls', rs, a, b, hl', _, _, _, h⟩ := join_probe h
  rw [hl] at hl'; cases hl'
  simp only [joinRows, Option.bind_eq_some_iff] at h
  obtain ⟨P, hP, h⟩ := h
  rw [mapM_length h, ← probe_fst hP, List.length_map]

/-- A left mark join returns exactly one record per left record. -/
theorem leftMark_length {l r : Rel} {c : Expr} {ls out : List Row} (hl : l.eval = some ls)
    (h : (Rel.join l r c none .leftMark).eval = some out) : out.length = ls.length := by
  obtain ⟨ls', rs, a, b, hl', _, _, _, h⟩ := join_probe h
  rw [hl] at hl'; cases hl'
  simp only [joinRows, Option.map_eq_some_iff] at h
  obtain ⟨P, hP, rfl⟩ := h
  rw [markRows, List.length_map, ← probe_fst hP, List.length_map]

/-- An inner join returns at most `|left| * |right|` records. -/
theorem inner_join_length {l r : Rel} {c : Expr} {ls rs out : List Row} (hl : l.eval = some ls)
    (hr : r.eval = some rs) (h : (Rel.join l r c none .inner).eval = some out) :
    out.length ≤ ls.length * rs.length := by
  obtain ⟨ls', rs', a, b, hl', hr', _, _, h⟩ := join_probe h
  rw [hl] at hl'; cases hl'
  rw [hr] at hr'; cases hr'
  simp only [joinRows, Option.map_eq_some_iff] at h
  obtain ⟨P, hP, rfl⟩ := h
  rw [← probe_fst hP, List.length_map]
  apply matchedRows_length_le
  intro g hg
  obtain ⟨o, _, hog⟩ := mapM_mem hP g hg
  simp only [Option.map_eq_some_iff] at hog
  obtain ⟨ms, hms, rfl⟩ := hog
  exact mapM_length hms

/-- The mark column, as specified for `LEFT_MARK`: `true` if some partner
satisfies the condition; otherwise `null` if the condition was `null` for some
partner; otherwise `false`. -/
theorem markValue_spec (ms : List (Row × Value)) :
    (markValue ms = .bool true ↔ ∃ m ∈ ms, m.2 = .bool true) ∧
    (markValue ms = .null ↔ (¬∃ m ∈ ms, m.2 = .bool true) ∧ ∃ m ∈ ms, m.2 = .null) ∧
    (markValue ms = .bool false ↔ (¬∃ m ∈ ms, m.2 = .bool true) ∧ ¬∃ m ∈ ms, m.2 = .null) := by
  have e₁ : (ms.any fun m => isTrue m.2) = true ↔ ∃ m ∈ ms, m.2 = .bool true := by
    simp [List.any_eq_true, isTrue]
  have e₂ : (ms.any fun m => m.2 == .null) = true ↔ ∃ m ∈ ms, m.2 = .null := by
    simp [List.any_eq_true]
  simp only [markValue]
  by_cases h₁ : (ms.any fun m => isTrue m.2) = true <;>
    by_cases h₂ : (ms.any fun m => m.2 == .null) = true <;>
    simp only [h₁, h₂, ite_true, ite_false, Bool.false_eq_true] <;> simp_all

end Substrait
