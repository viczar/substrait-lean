-- SPDX-License-Identifier: Apache-2.0
import Substrait

/-!
# Foundational lemmas

`Option`-valued `mapM`, and the typing judgement `Value.check` /
`Value.checkRow` under the nullability manipulations used by the relations.
-/

namespace Substrait

/-! ## `List.mapM` in `Option` -/

section MapM
variable {α β : Type} {f : α → Option β}

theorem mapM_cons_eq_some {a : α} {l : List α} {l' : List β} :
    (a :: l).mapM f = some l' ↔ ∃ b bs, f a = some b ∧ l.mapM f = some bs ∧ l' = b :: bs := by
  cases h : f a <;> cases h' : l.mapM f <;> simp [List.mapM_cons, h, h', eq_comm]

theorem mapM_length : ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l'.length = l.length
  | [], l', h => by simp at h; subst h; rfl
  | a :: l, l', h => by
      obtain ⟨b, bs, _, h2, rfl⟩ := mapM_cons_eq_some.1 h
      simp [mapM_length h2]

theorem mapM_mem : ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ y ∈ l', ∃ x ∈ l, f x = some y
  | [], l', h, y, hy => by simp at h; subst h; simp at hy
  | a :: l, l', h, y, hy => by
      obtain ⟨b, bs, h1, h2, rfl⟩ := mapM_cons_eq_some.1 h
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨a, by simp, h1⟩
      · obtain ⟨x, hx, hfx⟩ := mapM_mem h2 y hy
        exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem mapM_of_forall : ∀ {l : List α} {g : α → β}, (∀ x ∈ l, f x = some (g x)) →
    l.mapM f = some (l.map g)
  | [], _, _ => rfl
  | a :: l, g, h => by
      have ha := h a (by simp)
      have hl := mapM_of_forall (l := l) (g := g) fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp [List.mapM_cons, ha, hl]

theorem mapM_isSome : ∀ {l : List α}, (∀ x ∈ l, (f x).isSome) → ∃ l', l.mapM f = some l'
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (by simp))
      obtain ⟨bs, hbs⟩ := mapM_isSome (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
      exact ⟨b :: bs, by simp [List.mapM_cons, hb, hbs]⟩

/-- Pointwise view: result `i` is the image of input `i`. -/
theorem mapM_zip : ∀ {l : List α} {l' : List β}, l.mapM f = some l' →
    ∀ p ∈ l.zip l', f p.1 = some p.2
  | [], l', h, p, hp => by simp at hp
  | a :: l, l', h, p, hp => by
      obtain ⟨b, bs, h1, h2, rfl⟩ := mapM_cons_eq_some.1 h
      rcases List.mem_cons.1 hp with rfl | hp
      · exact h1
      · exact mapM_zip h2 p hp

end MapM

/-! ## Nullability -/

@[simp] theorem Ty.withNullable_nullable (t : Ty) (b : Bool) : (t.withNullable b).nullable = b := by
  cases t <;> rfl

@[simp] theorem Ty.withNullable_withNullable (t : Ty) (a b : Bool) :
    (t.withNullable a).withNullable b = t.withNullable b := by
  cases t <;> rfl

@[simp] theorem Ty.withNullable_self (t : Ty) : t.withNullable t.nullable = t := by
  cases t <;> rfl

theorem Ty.sameKind_iff {a b : Ty} : a.sameKind b = true ↔ a.withNullable false = b.withNullable false := by
  simp [Ty.sameKind]

theorem Ty.sameKind_refl (a : Ty) : a.sameKind a = true := by simp [Ty.sameKind]

theorem Ty.sameKind_symm {a b : Ty} (h : a.sameKind b = true) : b.sameKind a = true := by
  simp only [Ty.sameKind_iff] at *; exact h.symm

theorem Ty.sameKind_trans {a b c : Ty} (h1 : a.sameKind b = true) (h2 : b.sameKind c = true) :
    a.sameKind c = true := by
  simp only [Ty.sameKind_iff] at *; exact h1.trans h2

theorem Ty.sameKind_withNullable (a : Ty) (b : Bool) : a.sameKind (a.withNullable b) = true := by
  simp [Ty.sameKind]

/-! ## The typing judgement -/

@[simp] theorem check_null (t : Ty) : Value.check .null t = t.nullable := by
  cases t <;> simp [Value.check]

/-- For non-null values, the outermost nullability is irrelevant. -/
theorem check_withNullable {v : Value} (hv : v ≠ .null) (t : Ty) (b : Bool) :
    Value.check v (t.withNullable b) = Value.check v t := by
  cases v <;> cases t <;> simp_all [Value.check, Ty.withNullable]

theorem check_weaken {v : Value} {t : Ty} (h : Value.check v t = true) :
    Value.check v (t.withNullable true) = true := by
  by_cases hv : v = .null
  · subst hv; simp
  · rw [check_withNullable hv]; exact h

theorem check_of_sameKind {v : Value} {a b : Ty} (hk : a.sameKind b = true) (hv : v ≠ .null)
    (h : Value.check v a = true) : Value.check v b = true := by
  rw [← check_withNullable hv b false, ← Ty.sameKind_iff.1 hk, check_withNullable hv]
  exact h

theorem check_boolean {v : Value} {n : Bool} (h : Value.check v (boolTy n) = true) :
    (v = .null ∧ n = true) ∨ ∃ b, v = .bool b := by
  cases v <;> simp_all [Value.check, Prim.admits, Ty.nullable]

theorem check_intBacked {v : Value} {p : Prim} {n : Bool} (hp : p.intBacked = true)
    (h : Value.check v (.prim p n) = true) : (v = .null ∧ n = true) ∨ ∃ i, v = .int i := by
  cases v <;> cases p <;> simp_all [Value.check, Prim.admits, Ty.nullable, Prim.intBacked]

/-! ## Records -/

@[simp] theorem checkRow_nil_nil : Value.checkRow [] [] = true := by simp [Value.checkRow]

@[simp] theorem checkRow_cons_cons {v : Value} {vs : List Value} {t : Ty} {ts : List Ty} :
    Value.checkRow (v :: vs) (t :: ts) = (Value.check v t && Value.checkRow vs ts) := by
  simp [Value.checkRow]

@[simp] theorem checkRow_nil_cons {t : Ty} {ts : List Ty} : Value.checkRow [] (t :: ts) = false := by
  simp [Value.checkRow]

@[simp] theorem checkRow_cons_nil {v : Value} {vs : List Value} : Value.checkRow (v :: vs) [] = false := by
  simp [Value.checkRow]

theorem checkRow_length : ∀ {x : Row} {s : Schema}, Value.checkRow x s = true → x.length = s.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
      simp only [checkRow_cons_cons, Bool.and_eq_true] at h
      simp [checkRow_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem checkRow_append : ∀ {x₁ x₂ : Row} {s₁ s₂ : Schema}, Value.checkRow x₁ s₁ = true →
    Value.checkRow x₂ s₂ = true → Value.checkRow (x₁ ++ x₂) (s₁ ++ s₂) = true
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h₁, h₂ => by
      simp only [checkRow_cons_cons, Bool.and_eq_true] at h₁
      simp [h₁.1, checkRow_append h₁.2 h₂]
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => by simp at h

theorem checkRow_getElem? : ∀ {x : Row} {s : Schema} {i : Nat} {t : Ty}, Value.checkRow x s = true →
    s[i]? = some t → ∃ v, x[i]? = some v ∧ Value.check v t = true
  | [], [], _, _, _, hs => by simp at hs
  | v :: _, t' :: _, 0, t, h, hs => by
      simp only [checkRow_cons_cons, Bool.and_eq_true] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
      subst hs; exact ⟨v, rfl, h.1⟩
  | _ :: _, _ :: _, i + 1, _, h, hs => by
      simp only [checkRow_cons_cons, Bool.and_eq_true] at h
      simpa using checkRow_getElem? h.2 (by simpa using hs)
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp at h

theorem checkRow_nullable : ∀ {x : Row} {s : Schema}, Value.checkRow x s = true →
    Value.checkRow x (Schema.nullable s) = true
  | [], [], _ => by simp [Schema.nullable]
  | _ :: _, _ :: _, h => by
      simp only [checkRow_cons_cons, Bool.and_eq_true] at h
      have := checkRow_nullable h.2
      simp_all [Schema.nullable, check_weaken h.1]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem checkRow_nullRow : ∀ (s : Schema), Value.checkRow (nullRow s.length) (Schema.nullable s) = true
  | [] => by simp [nullRow, Schema.nullable]
  | t :: s => by
      have := checkRow_nullRow s
      simp_all [nullRow, Schema.nullable, List.replicate_succ]

/-- Emit remapping preserves conformance. -/
theorem checkRow_applyEmit {x : Row} {s : Schema} (h : Value.checkRow x s = true) :
    ∀ {e : Emit} {x' : Row} {s' : Schema}, applyEmit e s = some s' → applyEmit e x = some x' →
      Value.checkRow x' s' = true
  | none, x', s', hs, hx => by
      simp only [applyEmit, Option.some.injEq] at hs hx; subst hs hx; exact h
  | some m, x', s', hs, hx => by
      simp only [applyEmit] at hs hx
      induction m generalizing x' s' with
      | nil => simp at hs hx; subst hs hx; rfl
      | cons i m ih =>
          obtain ⟨t, ts, ht, hts, rfl⟩ := mapM_cons_eq_some.1 hs
          obtain ⟨v, vs, hv, hvs, rfl⟩ := mapM_cons_eq_some.1 hx
          obtain ⟨v', hv', hc⟩ := checkRow_getElem? h ht
          rw [hv] at hv'; cases hv'
          simp [hc, ih _ _ hts hvs]

@[simp] theorem emitRows_none (rows : List Row) : emitRows none rows = some rows := by
  have := mapM_of_forall (f := applyEmit (α := Value) none) (l := rows) (g := id) (fun _ _ => rfl)
  simpa [emitRows] using this

@[simp] theorem optSelect_none_fun : optSelect none = some := funext fun _ => rfl

@[simp] theorem optSelect_some_fun (c : Expr) : optSelect (some c) = selectRows c := funext fun _ => rfl

@[simp] theorem emitRows_none_fun : emitRows none = some := funext emitRows_none

theorem emitRows_sound {e : Emit} {s s' : Schema} {rows out : List Row} (hs : applyEmit e s = some s')
    (hrows : ∀ x ∈ rows, Value.checkRow x s = true) (h : emitRows e rows = some out) :
    ∀ x ∈ out, Value.checkRow x s' = true := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := mapM_mem h x hx
  exact checkRow_applyEmit (hrows y hy) hs hyx

/-! ## Null masks: which fields of a record are `null` -/

/-- `maskLe a b`: pointwise `a → b`, with equal lengths. -/
def maskLe : List Bool → List Bool → Bool
  | [], [] => true
  | a :: as, b :: bs => (!a || b) && maskLe as bs
  | _, _ => false

def nullMask (x : Row) : List Bool := x.map (· == .null)

theorem maskLe_length : ∀ {a b : List Bool}, maskLe a b = true → a.length = b.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
      simp only [maskLe, Bool.and_eq_true] at h
      simp [maskLe_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [maskLe] at h

theorem maskLe_nulls : ∀ {x : Row} {s : Schema}, Value.checkRow x s = true →
    maskLe (nullMask x) (Schema.nulls s) = true
  | [], [], _ => rfl
  | v :: _, t :: _, h => by
      simp only [checkRow_cons_cons, Bool.and_eq_true] at h
      have := maskLe_nulls h.2
      by_cases hv : v = .null
      · subst hv; simp_all [maskLe, nullMask, Schema.nulls]
      · simp_all [maskLe, nullMask, Schema.nulls]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem maskLe_and : ∀ {m a b : List Bool}, maskLe m a = true → maskLe m b = true →
    maskLe m (List.zipWith (· && ·) a b) = true
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, h₁, h₂ => by
      simp only [maskLe, Bool.and_eq_true] at h₁ h₂
      simp only [List.zipWith_cons_cons, maskLe, Bool.and_eq_true]
      refine ⟨?_, maskLe_and h₁.2 h₂.2⟩
      revert h₁ h₂; cases ‹Bool› <;> simp_all
  | [], [], _ :: _, _, h | [], _ :: _, _, h, _ | _ :: _, [], _, h, _
  | _ :: _, _ :: _, [], _, h => by simp [maskLe] at h

theorem maskLe_or_left : ∀ {m a b : List Bool}, maskLe m a = true → b.length = a.length →
    maskLe m (List.zipWith (· || ·) a b) = true
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, h, hl => by
      simp only [maskLe, Bool.and_eq_true] at h
      simp only [List.zipWith_cons_cons, maskLe, Bool.and_eq_true]
      refine ⟨?_, maskLe_or_left h.2 (by simpa using hl)⟩
      revert h; cases ‹Bool› <;> simp_all
  | [], [], _ :: _, _, hl | _ :: _, _ :: _, [], _, hl => by simp at hl
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [maskLe] at h

theorem maskLe_or_right : ∀ {m a b : List Bool}, maskLe m b = true → a.length = b.length →
    maskLe m (List.zipWith (· || ·) a b) = true := by
  intro m a b h hl
  rw [List.zipWith_comm]
  simpa [Bool.or_comm] using maskLe_or_left h hl

theorem maskLe_replicate_true : ∀ {m : List Bool} {n : Nat}, m.length = n →
    maskLe m (List.replicate n true) = true
  | [], 0, _ => rfl
  | _ :: _, n + 1, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [maskLe, List.replicate_succ, maskLe_replicate_true h]
  | [], _ + 1, h | _ :: _, 0, h => by simp at h

@[simp] theorem Schema.nulls_length (s : Schema) : (Schema.nulls s).length = s.length := by
  simp [Schema.nulls]

theorem anyNulls_length : ∀ {n : Nat} {ss : List Schema}, (∀ s ∈ ss, s.length = n) →
    (anyNulls n ss).length = n
  | _, [], _ => by simp [anyNulls]
  | n, s :: ss, h => by
      have := anyNulls_length (n := n) (ss := ss) fun s hs => h s (List.mem_cons_of_mem _ hs)
      simp [anyNulls, this, h s (by simp)]

theorem allNulls_length : ∀ {n : Nat} {ss : List Schema}, (∀ s ∈ ss, s.length = n) →
    (allNulls n ss).length = n
  | _, [], _ => by simp [allNulls]
  | n, s :: ss, h => by
      have := allNulls_length (n := n) (ss := ss) fun s hs => h s (List.mem_cons_of_mem _ hs)
      simp [allNulls, this, h s (by simp)]

theorem maskLe_anyNulls : ∀ {n : Nat} {ss : List Schema} {m : List Bool} {s : Schema},
    (∀ s ∈ ss, s.length = n) → s ∈ ss → maskLe m (Schema.nulls s) = true →
    maskLe m (anyNulls n ss) = true
  | _, [], _, _, _, hs, _ => by simp at hs
  | n, s' :: ss, m, s, hl, hs, h => by
      simp only [anyNulls]
      have hl' : ∀ s ∈ ss, s.length = n := fun s hs => hl s (List.mem_cons_of_mem _ hs)
      rcases List.mem_cons.1 hs with rfl | hs
      · exact maskLe_or_left h (by simp [anyNulls_length hl', hl s (by simp)])
      · exact maskLe_or_right (maskLe_anyNulls hl' hs h) (by simp [anyNulls_length hl', hl s' (by simp)])

theorem maskLe_allNulls : ∀ {n : Nat} {ss : List Schema} {m : List Bool}, m.length = n →
    (∀ s ∈ ss, maskLe m (Schema.nulls s) = true) → maskLe m (allNulls n ss) = true
  | _, [], _, hm, _ => by simp [allNulls, maskLe_replicate_true hm]
  | _, s :: ss, _, hm, h => by
      simp only [allNulls]
      exact maskLe_and (h s (by simp)) (maskLe_allNulls hm fun s hs => h s (List.mem_cons_of_mem _ hs))

/-! ## Compatible schemas -/

theorem compatible_length : ∀ {a b : Schema}, compatible a b = true → a.length = b.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
      simp only [compatible, Bool.and_eq_true] at h
      simp [compatible_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [compatible] at h

theorem compatible_symm : ∀ {a b : Schema}, compatible a b = true → compatible b a = true
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
      simp only [compatible, Bool.and_eq_true] at h ⊢
      exact ⟨Ty.sameKind_symm h.1, compatible_symm h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [compatible] at h

theorem compatible_trans : ∀ {a b c : Schema}, compatible a b = true → compatible b c = true →
    compatible a c = true
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, h₁, h₂ => by
      simp only [compatible, Bool.and_eq_true] at h₁ h₂ ⊢
      exact ⟨Ty.sameKind_trans h₁.1 h₂.1, compatible_trans h₁.2 h₂.2⟩
  | [], [], _ :: _, _, h | [], _ :: _, _, h, _ | _ :: _, [], _, h, _
  | _ :: _, _ :: _, [], _, h => by simp [compatible] at h

theorem compatible_refl : ∀ (a : Schema), compatible a a = true
  | [] => rfl
  | t :: ts => by simp [compatible, Ty.sameKind_refl, compatible_refl ts]

theorem compatible_zipWith : ∀ {p : Schema} {bs : List Bool}, bs.length = p.length →
    compatible p (List.zipWith Ty.withNullable p bs) = true
  | [], [], _ => rfl
  | t :: p, b :: bs, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [compatible, Ty.sameKind_withNullable, compatible_zipWith h]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem nulls_zipWith : ∀ {p : Schema} {bs : List Bool}, bs.length = p.length →
    Schema.nulls (List.zipWith Ty.withNullable p bs) = bs
  | [], [], _ => rfl
  | t :: p, b :: bs, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have := nulls_zipWith h
      simp_all [Schema.nulls]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- A record of schema `s` also has any compatible schema `o` whose nullable
fields cover the record's nulls. -/
theorem checkRow_transfer : ∀ {x : Row} {s o : Schema}, Value.checkRow x s = true →
    compatible s o = true → maskLe (nullMask x) (Schema.nulls o) = true → Value.checkRow x o = true
  | [], [], [], _, _, _ => rfl
  | v :: _, t :: _, u :: _, h, hc, hm => by
      simp only [checkRow_cons_cons, Bool.and_eq_true] at h ⊢
      simp only [compatible, Bool.and_eq_true] at hc
      simp only [nullMask, List.map_cons, Schema.nulls, maskLe, Bool.and_eq_true] at hm
      refine ⟨?_, checkRow_transfer h.2 hc.2 hm.2⟩
      by_cases hv : v = .null
      · subst hv; simpa using hm.1
      · exact check_of_sameKind hc.1 hv h.1
  | [], [], _ :: _, _, hc, _ => by simp [compatible] at hc
  | _ :: _, _ :: _, [], _, hc, _ => by simp [compatible] at hc
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => by simp at h

end Substrait
