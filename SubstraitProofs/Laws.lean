-- SPDX-License-Identifier: Apache-2.0
import SubstraitProofs.Soundness

/-!
# Algebraic laws

Plan rewrites that a producer or optimizer may rely on, proven against the
evaluation semantics. Laws that change which expressions get evaluated
(fusing or reordering filters, pushing predicates down) hold for *valid*
plans: the schema soundness theorem guarantees well-typed conditions never
fail, so evaluating them on more or fewer records cannot introduce errors.
-/

namespace Substrait

/-! ## Evaluation of total conditions -/

/-- `c` evaluates to `true` on `x`. -/
def holds (c : Expr) (x : Row) : Bool := isTrue ((c.eval x).getD .null)

theorem selectRows_total {c : Expr} {rows : List Row} (h : ∀ x ∈ rows, (c.eval x).isSome) :
    selectRows c rows = some (rows.filter (holds c)) := by
  have hm : rows.mapM (fun r => (c.eval r).map fun v => (r, v)) =
      some (rows.map fun r => (r, (c.eval r).getD .null)) := by
    apply mapM_of_forall
    intro x hx
    have := h x hx
    cases hc : c.eval x <;> simp_all
  simp only [selectRows, hm, Option.map_some, Option.some.injEq, List.filter_map, List.map_map]
  have hfst : ((fun x : Row × Value => x.fst) ∘ fun r => (r, (c.eval r).getD .null)) = id := rfl
  rw [hfst, List.map_id]
  rfl

theorem isPredicate_iff {s : Schema} {e : Expr} :
    e.isPredicate s = true ↔ ∃ n, e.typeOf s = some (boolTy n) := by
  simp only [Expr.isPredicate]
  split
  · rename_i n h; exact ⟨fun _ => ⟨n, h⟩, fun _ => rfl⟩
  · rename_i h
    exact ⟨fun h' => (by cases h'), fun ⟨n, hn⟩ => absurd hn (h n)⟩

theorem predicate_total {s : Schema} {c : Expr} {rows : List Row} (hrows : Conforms s rows)
    (hc : c.isPredicate s = true) : ∀ x ∈ rows, (c.eval x).isSome := by
  intro x hx
  obtain ⟨_, hn⟩ := isPredicate_iff.1 hc
  exact Expr.eval_isSome (hrows x hx) hn

theorem and_isPredicate {s : Schema} {p q : Expr} (hq : q.isPredicate s = true)
    (hp : p.isPredicate s = true) : (Expr.and q p).isPredicate s = true := by
  obtain ⟨n, hn⟩ := isPredicate_iff.1 hq
  obtain ⟨m, hm⟩ := isPredicate_iff.1 hp
  exact isPredicate_iff.2 ⟨n || m, by simp [Expr.typeOf, hn, hm]⟩

/-- On predicates, Kleene `and` is `true` exactly when both sides are. -/
theorem holds_and {s : Schema} {x : Row} {p q : Expr} (hx : Value.checkRow x s = true)
    (hq : q.isPredicate s = true) (hp : p.isPredicate s = true) :
    holds (.and q p) x = (holds q x && holds p x) := by
  obtain ⟨vq, hvq, hq'⟩ := Expr.eval_predicate hx hq
  obtain ⟨vp, hvp, hp'⟩ := Expr.eval_predicate hx hp
  simp only [holds, Expr.eval, hvq, hvp]
  rcases hq' with rfl | ⟨a, rfl⟩ <;> rcases hp' with rfl | ⟨b, rfl⟩ <;>
    (try cases a) <;> (try cases b) <;> simp [kleeneAnd, isTrue]

/-! ## Filters -/

/-- Two stacked filters are one filter on the conjunction. -/
theorem filter_fusion {r : Rel} {s : Schema} {p q : Expr} {emit : Emit} (hs : r.schema = some s)
    (hq : q.isPredicate s = true) (hp : p.isPredicate s = true) :
    (Rel.filter (.filter r q) p emit).eval = (Rel.filter r (.and q p) emit).eval := by
  cases he : r.eval with
  | none => simp [Rel.eval, he]
  | some rows =>
      have hrows := Rel.eval_sound r hs he
      have hsub : Conforms s (rows.filter (holds q)) := fun x hx => hrows x (List.mem_filter.1 hx).1
      have key : (rows.filter (holds q)).filter (holds p) = rows.filter (holds (.and q p)) := by
        rw [List.filter_filter]
        exact List.filter_congr fun x hx => by rw [holds_and (hrows x hx) hq hp, Bool.and_comm]
      simp only [Rel.eval, he, Option.bind_some, emitRows_none_fun,
        selectRows_total (predicate_total hrows hq), selectRows_total (predicate_total hsub hp),
        selectRows_total (predicate_total hrows (and_isPredicate hq hp)), key]

/-- Filters commute. -/
theorem filter_comm {r : Rel} {s : Schema} {p q : Expr} {emit : Emit} (hs : r.schema = some s)
    (hq : q.isPredicate s = true) (hp : p.isPredicate s = true) :
    (Rel.filter (.filter r q) p emit).eval = (Rel.filter (.filter r p) q emit).eval := by
  rw [filter_fusion hs hq hp, filter_fusion hs hp hq]
  cases he : r.eval with
  | none => simp [Rel.eval, he]
  | some rows =>
      have hrows := Rel.eval_sound r hs he
      have key : rows.filter (holds (.and q p)) = rows.filter (holds (.and p q)) :=
        List.filter_congr fun x hx => by
          rw [holds_and (hrows x hx) hq hp, holds_and (hrows x hx) hp hq, Bool.and_comm]
      simp only [Rel.eval, he, Option.bind_some,
        selectRows_total (predicate_total hrows (and_isPredicate hq hp)),
        selectRows_total (predicate_total hrows (and_isPredicate hp hq)), key]

/-! ## Cross products -/

theorem crossRows_assoc (a b c : List Row) :
    crossRows (crossRows a b) c = crossRows a (crossRows b c) := by
  simp [crossRows, List.flatMap_assoc, List.flatMap_map, List.map_flatMap, Function.comp_def]

theorem cross_assoc (a b c : Rel) (emit : Emit) :
    (Rel.cross (.cross a b) c emit).eval = (Rel.cross a (.cross b c) emit).eval := by
  cases ha : a.eval <;> cases hb : b.eval <;> cases hc : c.eval <;>
    simp [Rel.eval, ha, hb, hc, crossRows_assoc]

theorem cross_assoc_schema (a b c : Rel) (emit : Emit) :
    (Rel.cross (.cross a b) c emit).schema = (Rel.cross a (.cross b c) emit).schema := by
  cases ha : a.schema <;> cases hb : b.schema <;> cases hc : c.schema <;>
    simp [Rel.schema, ha, hb, hc, applyEmit]

theorem crossRows_length (ls rs : List Row) : (crossRows ls rs).length = ls.length * rs.length := by
  induction ls with
  | nil => simp [crossRows]
  | cons l ls ih => simp [crossRows, List.flatMap_cons] at *; rw [ih]; simp [Nat.succ_mul, Nat.add_comm]

theorem filter_crossRows {q : Row → Bool} {ls rs : List Row} (h : ∀ o ∈ ls, ∀ i ∈ rs, q (o ++ i) = q o) :
    (crossRows ls rs).filter q = crossRows (ls.filter q) rs := by
  induction ls with
  | nil => rfl
  | cons o ls ih =>
      have ih := ih fun o' ho' i hi => h o' (List.mem_cons_of_mem _ ho') i hi
      have hconst : (rs.map (o ++ ·)).filter q = if q o then rs.map (o ++ ·) else [] := by
        rw [List.filter_map]
        have : rs.filter (q ∘ (o ++ ·)) = rs.filter fun _ => q o :=
          List.filter_congr fun i hi => h o (by simp) i hi
        rw [this]
        cases q o
        · simp
        · rw [List.filter_eq_self.2 fun _ _ => rfl]; simp
      simp only [crossRows, List.flatMap_cons, List.filter_append] at ih ⊢
      rw [hconst, ih, List.filter_cons]
      cases q o <;> simp [List.flatMap_cons]

/-- A filter that only reads the left input can be pushed below a cross product. -/
theorem filter_cross_pushdown {l r : Rel} {a : Schema} {p : Expr} {emit : Emit}
    (hl : l.schema = some a) (hp : p.isPredicate a = true)
    (href : p.refsBelow a.length = true) :
    (Rel.filter (.cross l r) p emit).eval = (Rel.cross (.filter l p) r emit).eval := by
  cases hle : l.eval with
  | none => cases hre : r.eval <;> simp [Rel.eval, hle, hre]
  | some ls =>
  cases hre : r.eval with
  | none => simp [Rel.eval, hle, hre]
  | some rs =>
      have hls := Rel.eval_sound l hl hle
      have happ : ∀ o ∈ ls, ∀ i ∈ rs, p.eval (o ++ i) = p.eval o := fun o ho i _ =>
        Expr.eval_append (by rw [checkRow_length (hls o ho)]; exact href)
      have htotal : ∀ x ∈ crossRows ls rs, (p.eval x).isSome := by
        intro x hx
        simp only [crossRows, List.mem_flatMap, List.mem_map] at hx
        obtain ⟨o, ho, i, hi, rfl⟩ := hx
        rw [happ o ho i hi]
        exact predicate_total hls hp o ho
      simp only [Rel.eval, hle, hre, Option.bind_some, emitRows_none_fun, selectRows_total htotal,
        selectRows_total (predicate_total hls hp)]
      rw [filter_crossRows fun o ho i hi => by simp only [holds, happ o ho i hi]]

/-! ## Joins as filtered cross products -/

theorem probe_total {c : Expr} {mk : Row → Row → Row} {outer inner : List Row}
    (h : ∀ o ∈ outer, ∀ i ∈ inner, (c.eval (mk o i)).isSome) :
    probe c mk outer inner =
      some (outer.map fun o => (o, inner.map fun i => (i, (c.eval (mk o i)).getD .null))) := by
  apply mapM_of_forall
  intro o ho
  have : inner.mapM (fun i => (c.eval (mk o i)).map fun v => (i, v)) =
      some (inner.map fun i => (i, (c.eval (mk o i)).getD .null)) := by
    apply mapM_of_forall
    intro i hi
    have := h o ho i hi
    cases hc : c.eval (mk o i) <;> simp_all
  simp [this]

/-- An inner join is a filter over the cross product (`logical_relations.md`, "Join Operation"). -/
theorem inner_join_eq_filter_cross {l r : Rel} {a b : Schema} {c : Expr} {emit : Emit}
    (hl : l.schema = some a) (hr : r.schema = some b) (hc : c.isPredicate (a ++ b) = true) :
    (Rel.join l r c none .inner emit).eval = (Rel.filter (.cross l r) c emit).eval := by
  cases hle : l.eval with
  | none => cases hre : r.eval <;> simp [Rel.eval, hle, hre, hl, hr]
  | some ls =>
  cases hre : r.eval with
  | none => simp [Rel.eval, hle, hre, hl, hr]
  | some rs =>
      have hcross := crossRows_sound (Rel.eval_sound l hl hle) (Rel.eval_sound r hr hre)
      have htotal := predicate_total hcross hc
      have hpairs : ∀ o ∈ ls, ∀ i ∈ rs, (c.eval (lr o i)).isSome := fun o ho i hi =>
        htotal _ (by simp only [crossRows, List.mem_flatMap, List.mem_map]; exact ⟨o, ho, i, hi, rfl⟩)
      simp only [Rel.eval, hle, hre, hl, hr, Option.bind_some, emitRows_none_fun, optSelect_none_fun,
        joinRows, probe_total hpairs, Option.map_some, selectRows_total htotal]
      simp [matchedRows, hits, crossRows, List.filter_flatMap, List.filter_map, List.map_map,
        List.flatMap_map, Function.comp_def, holds, lr]

theorem trueLit_isPredicate (s : Schema) : Expr.trueLit.isPredicate s = true := by
  simp [Expr.trueLit, Expr.isPredicate, Expr.typeOf, Value.check, Prim.admits, Ty.wf, Prim.wf]

/-- "Join Expression ... Can be the literal True": an inner join on `true` is a cross product. -/
theorem inner_join_true_eq_cross {l r : Rel} {a b : Schema} {emit : Emit}
    (hl : l.schema = some a) (hr : r.schema = some b) :
    (Rel.join l r .trueLit none .inner emit).eval = (Rel.cross l r emit).eval := by
  rw [inner_join_eq_filter_cross hl hr (trueLit_isPredicate _)]
  cases hle : l.eval <;> cases hre : r.eval <;>
    simp only [Rel.eval, hle, hre, Option.bind_none, Option.bind_some, emitRows_none_fun]
  rw [selectRows_total fun _ _ => rfl, Option.bind_some,
    (List.filter_eq_self (p := holds .trueLit)).2 fun _ _ => rfl]

/-- "Post-Join Filter ... Semantically equivalent to placing a Filter directly above the join." -/
theorem postJoinFilter_eq_filter (l r : Rel) (c p : Expr) (t : JoinType) (emit : Emit) :
    (Rel.join l r c (some p) t emit).eval = (Rel.filter (.join l r c none t) p emit).eval := by
  cases hle : l.eval <;> cases hre : r.eval <;> cases hl : l.schema <;> cases hr : r.schema <;>
    simp [Rel.eval, hle, hre, hl, hr]

theorem postJoinFilter_eq_filter_schema (l r : Rel) (c p : Expr) (t : JoinType) (emit : Emit) :
    (Rel.join l r c (some p) t emit).schema = (Rel.filter (.join l r c none t) p emit).schema := by
  cases hl : l.schema <;> cases hr : r.schema <;> simp only [Rel.schema, hl, hr]
  rename_i a b
  by_cases hc : c.isPredicate (a ++ b) = true <;> simp [hc, optPredicate, applyEmit]

/-! ## Fetch -/

/-- The count of two stacked fetches. -/
def composeCount (c₁ : Option Nat) (o₂ : Nat) (c₂ : Option Nat) : Option Nat :=
  match c₁, c₂ with
  | none, c₂ => c₂
  | some n, none => some (n - o₂)
  | some n, some m => some (min m (n - o₂))

theorem fetchRows_fetchRows (o₁ o₂ : Nat) (c₁ c₂ : Option Nat) (rows : List Row) :
    fetchRows o₂ c₂ (fetchRows o₁ c₁ rows) = fetchRows (o₁ + o₂) (composeCount c₁ o₂ c₂) rows := by
  cases c₁ <;> cases c₂ <;> simp [fetchRows, composeCount, List.drop_drop, List.drop_take, List.take_take]

/-- Two stacked fetches are one fetch. -/
theorem fetch_fusion (r : Rel) (o₁ o₂ : Nat) (c₁ c₂ : Option Nat) (emit : Emit) :
    (Rel.fetch (.fetch r o₁ c₁) o₂ c₂ emit).eval = (Rel.fetch r (o₁ + o₂) (composeCount c₁ o₂ c₂) emit).eval := by
  cases he : r.eval <;> simp [Rel.eval, he, fetchRows_fetchRows]

/-! ## Union all -/

/-- `UNION ALL` is commutative as a multiset. -/
theorem unionAll_comm {a b : List Row} : (setRows .unionAll a [b]).Perm (setRows .unionAll b [a]) := by
  simp [setRows, List.perm_append_comm]

/-- Nested `UNION ALL`s flatten. -/
theorem unionAll_assoc (a b c : Rel) (emit : Emit) :
    (Rel.set .unionAll (.set .unionAll a [b]) [c] emit).eval = (Rel.set .unionAll a [b, c] emit).eval := by
  cases ha : a.eval <;> cases hb : b.eval <;> cases hc : c.eval <;>
    simp [Rel.eval, Rel.evals, ha, hb, hc, setRows]

end Substrait
