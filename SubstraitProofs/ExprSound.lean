-- SPDX-License-Identifier: Apache-2.0
import SubstraitProofs.Lemmas

/-!
# Expression type soundness

A well-typed expression, evaluated on a record of its input schema, never
fails and produces a value of its derived type (including the derived
nullability).
-/

namespace Substrait

theorem nullableEq_cases (a b : Value) :
    (nullableEq a b = .null ∧ (a = .null ∨ b = .null)) ∨ ∃ c, nullableEq a b = .bool c := by
  cases a <;> cases b <;> simp [nullableEq]

namespace Expr

theorem eval_sound {s : Schema} {row : Row} (hrow : Value.checkRow row s = true) :
    ∀ {e : Expr} {t : Ty}, e.typeOf s = some t → ∃ v, e.eval row = some v ∧ Value.check v t = true
  | .lit v t', t, h => by
      simp only [typeOf] at h
      split at h
      · cases h; simp_all [eval]
      · cases h
  | .field i, t, h => checkRow_getElem? hrow h
  | .and a b, t, h => by
      simp only [typeOf] at h
      split at h
      · rename_i na nb ha hb
        cases h
        obtain ⟨va, hva, hca⟩ := eval_sound hrow ha
        obtain ⟨vb, hvb, hcb⟩ := eval_sound hrow hb
        simp only [eval, hva, hvb]
        rcases check_boolean hca with ⟨rfl, rfl⟩ | ⟨x, rfl⟩ <;>
          rcases check_boolean hcb with ⟨rfl, rfl⟩ | ⟨y, rfl⟩ <;>
          (try cases x) <;> (try cases y) <;> simp [kleeneAnd, Value.check, Prim.admits, Ty.nullable]
      · cases h
  | .or a b, t, h => by
      simp only [typeOf] at h
      split at h
      · rename_i na nb ha hb
        cases h
        obtain ⟨va, hva, hca⟩ := eval_sound hrow ha
        obtain ⟨vb, hvb, hcb⟩ := eval_sound hrow hb
        simp only [eval, hva, hvb]
        rcases check_boolean hca with ⟨rfl, rfl⟩ | ⟨x, rfl⟩ <;>
          rcases check_boolean hcb with ⟨rfl, rfl⟩ | ⟨y, rfl⟩ <;>
          (try cases x) <;> (try cases y) <;> simp [kleeneOr, Value.check, Prim.admits, Ty.nullable]
      · cases h
  | .not a, t, h => by
      simp only [typeOf] at h
      split at h
      · rename_i n ha
        cases h
        obtain ⟨va, hva, hca⟩ := eval_sound hrow ha
        simp only [eval, hva]
        rcases check_boolean hca with ⟨rfl, rfl⟩ | ⟨x, rfl⟩ <;>
          simp [kleeneNot, Value.check, Prim.admits, Ty.nullable]
      · cases h
  | .eq a b, t, h => by
      simp only [typeOf] at h
      split at h
      · rename_i ta tb ha hb
        split at h
        · cases h
          obtain ⟨va, hva, hca⟩ := eval_sound hrow ha
          obtain ⟨vb, hvb, hcb⟩ := eval_sound hrow hb
          simp only [eval, hva, hvb, Option.some.injEq, exists_eq_left']
          rcases nullableEq_cases va vb with ⟨he, rfl | rfl⟩ | ⟨c, he⟩
          · simp_all [Ty.nullable]
          · simp_all [Ty.nullable]
          · simp [he, Value.check, Prim.admits]
        · cases h
      · cases h
  | .lt a b, t, h => by
      simp only [typeOf] at h
      split at h
      · rename_i p na q nb ha hb
        split at h
        · rename_i hpq
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpq
          obtain ⟨rfl, hp⟩ := hpq
          obtain ⟨va, hva, hca⟩ := eval_sound hrow ha
          obtain ⟨vb, hvb, hcb⟩ := eval_sound hrow hb
          simp only [eval, hva, hvb]
          rcases check_intBacked hp hca with ⟨rfl, rfl⟩ | ⟨x, rfl⟩ <;>
            rcases check_intBacked hp hcb with ⟨rfl, rfl⟩ | ⟨y, rfl⟩ <;>
            simp [nullableLt, Value.check, Prim.admits, Ty.nullable]
        · cases h
      · cases h
  | .isNull a, t, h => by
      simp only [typeOf] at h
      split at h
      · rename_i ta ha
        cases h
        obtain ⟨va, hva, _⟩ := eval_sound hrow ha
        simp [eval, hva, Value.check, Prim.admits]
      · cases h

/-- Well-typed expressions never fail on records of their input schema. -/
theorem eval_isSome {s : Schema} {row : Row} {e : Expr} {t : Ty} (hrow : Value.checkRow row s = true)
    (h : e.typeOf s = some t) : (e.eval row).isSome := by
  obtain ⟨v, hv, _⟩ := eval_sound hrow h
  simp [hv]

/-- A predicate evaluates to `true`, `false`, or `null`. -/
theorem eval_predicate {s : Schema} {row : Row} {e : Expr} (hrow : Value.checkRow row s = true)
    (h : e.isPredicate s = true) : ∃ v, e.eval row = some v ∧ (v = .null ∨ ∃ b, v = .bool b) := by
  simp only [isPredicate] at h
  split at h
  · rename_i n hty
    obtain ⟨v, hv, hc⟩ := eval_sound hrow hty
    exact ⟨v, hv, (check_boolean hc).imp (·.1) id⟩
  · cases h

/-! ## Expressions that only read a prefix of the record -/

theorem eval_append {l r : Row} : ∀ {e : Expr}, e.refsBelow l.length = true →
    e.eval (l ++ r) = e.eval l
  | .lit .., _ => rfl
  | .field i, h => by
      simp only [refsBelow, decide_eq_true_eq] at h
      simp [eval, List.getElem?_append_left h]
  | .and a b, h | .or a b, h | .eq a b, h | .lt a b, h => by
      simp only [refsBelow, Bool.and_eq_true] at h
      simp [eval, eval_append h.1, eval_append h.2]
  | .not a, h | .isNull a, h => by
      simp only [refsBelow] at h
      simp [eval, eval_append h]

theorem typeOf_append {s₁ s₂ : Schema} : ∀ {e : Expr}, e.refsBelow s₁.length = true →
    e.typeOf (s₁ ++ s₂) = e.typeOf s₁
  | .lit .., _ => rfl
  | .field i, h => by
      simp only [refsBelow, decide_eq_true_eq] at h
      simp [typeOf, List.getElem?_append_left h]
  | .and a b, h | .or a b, h | .eq a b, h | .lt a b, h => by
      simp only [refsBelow, Bool.and_eq_true] at h
      simp [typeOf, typeOf_append h.1, typeOf_append h.2]
  | .not a, h | .isNull a, h => by
      simp only [refsBelow] at h
      simp [typeOf, typeOf_append h]

end Expr

end Substrait
