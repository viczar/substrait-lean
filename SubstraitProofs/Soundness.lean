-- SPDX-License-Identifier: Apache-2.0
import SubstraitProofs.ExprSound
import SubstraitProofs.SetOps
import SubstraitProofs.Window

/-!
# Schema soundness

The main metatheorem: if a plan is valid (`Rel.schema r = some s`) and its
execution succeeds (`Rel.eval r = some rows`), every produced record conforms
to the derived schema — field count, field types, value ranges, and in
particular the output-nullability rules of every relation.

This checks the documented output-type derivations (joins, set operations,
grouping sets, window functions, emit) against the documented runtime behaviour.
-/

namespace Substrait

/-! ## Pointwise relations between lists -/

inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 R [] []
  | cons {a b as bs} : R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

theorem Forall2.exists_left {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, Forall2 R as bs → ∀ b ∈ bs, ∃ a ∈ as, R a b
  | _, _, .nil, _, hb => by simp at hb
  | _, _, .cons hab h, b, hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨_, by simp, hab⟩
      · obtain ⟨a, ha, h'⟩ := h.exists_left b hb
        exact ⟨a, List.mem_cons_of_mem _ ha, h'⟩

theorem Forall2.exists_right {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, Forall2 R as bs → ∀ a ∈ as, ∃ b ∈ bs, R a b
  | _, _, .nil, _, ha => by simp at ha
  | _, _, .cons hab h, a, ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨_, by simp, hab⟩
      · obtain ⟨b, hb, h'⟩ := h.exists_right a ha
        exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

/-- All records of `rows` conform to `s`. -/
abbrev Conforms (s : Schema) (rows : List Row) : Prop := ∀ x ∈ rows, Value.checkRow x s = true

/-! ## Filter, project, cross -/

theorem selectRows_sub {c : Expr} {rows out : List Row} (h : selectRows c rows = some out) :
    ∀ x ∈ out, x ∈ rows := by
  simp only [selectRows, Option.map_eq_some_iff] at h
  obtain ⟨ps, hps, rfl⟩ := h
  intro x hx
  simp only [List.mem_map, List.mem_filter] at hx
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hx
  obtain ⟨r, hr, hrp⟩ := mapM_mem hps p hp
  simp only [Option.map_eq_some_iff] at hrp
  obtain ⟨v, _, rfl⟩ := hrp
  exact hr

theorem optSelect_sub {c : Option Expr} {rows out : List Row} (h : optSelect c rows = some out) :
    ∀ x ∈ out, x ∈ rows := by
  cases c with
  | none => simp only [optSelect, Option.some.injEq] at h; subst h; exact fun _ hx => hx
  | some c => exact selectRows_sub h

theorem evalAll_sound {s : Schema} {row : Row} (hrow : Value.checkRow row s = true) :
    ∀ {es : List Expr} {ts : Schema} {vs : Row}, es.mapM (Expr.typeOf s) = some ts →
      es.mapM (Expr.eval row) = some vs → Value.checkRow vs ts = true
  | [], ts, vs, h₁, h₂ => by simp at h₁ h₂; subst h₁ h₂; rfl
  | e :: es, ts, vs, h₁, h₂ => by
      obtain ⟨t, ts', ht, hts, rfl⟩ := mapM_cons_eq_some.1 h₁
      obtain ⟨v, vs', hv, hvs, rfl⟩ := mapM_cons_eq_some.1 h₂
      obtain ⟨v', hv', hc⟩ := Expr.eval_sound hrow ht
      rw [hv] at hv'; cases hv'
      simp [hc, evalAll_sound hrow hts hvs]

theorem projectRows_sound {s ts : Schema} {es : List Expr} {rows out : List Row}
    (hrows : Conforms s rows) (hts : es.mapM (Expr.typeOf s) = some ts)
    (h : projectRows es rows = some out) : Conforms (s ++ ts) out := by
  intro x hx
  obtain ⟨r, hr, hrx⟩ := mapM_mem h x hx
  simp only [Option.map_eq_some_iff] at hrx
  obtain ⟨vs, hvs, rfl⟩ := hrx
  exact checkRow_append (hrows r hr) (evalAll_sound (hrows r hr) hts hvs)

theorem crossRows_sound {a b : Schema} {ls rs : List Row} (hl : Conforms a ls) (hr : Conforms b rs) :
    Conforms (a ++ b) (crossRows ls rs) := by
  intro x hx
  simp only [crossRows, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨l, hl', r, hr', rfl⟩ := hx
  exact checkRow_append (hl l hl') (hr r hr')

/-! ## Joins -/

theorem probe_mem {c : Expr} {mk : Row → Row → Row} {outer inner : List Row} {P : Probe}
    (h : probe c mk outer inner = some P) : ∀ g ∈ P, g.1 ∈ outer ∧ ∀ m ∈ g.2, m.1 ∈ inner := by
  intro g hg
  obtain ⟨o, ho, hog⟩ := mapM_mem h g hg
  simp only [Option.map_eq_some_iff] at hog
  obtain ⟨ms, hms, rfl⟩ := hog
  refine ⟨ho, fun m hm => ?_⟩
  obtain ⟨i, hi, him⟩ := mapM_mem hms m hm
  simp only [Option.map_eq_some_iff] at him
  obtain ⟨v, _, rfl⟩ := him
  exact hi

theorem hits_mem {ms : List (Row × Value)} {i : Row} (h : i ∈ hits ms) : ∃ m ∈ ms, m.1 = i := by
  simp only [hits, List.mem_map, List.mem_filter] at h
  obtain ⟨m, ⟨hm, _⟩, rfl⟩ := h
  exact ⟨m, hm, rfl⟩

section JoinParts
variable {c : Expr} {mk : Row → Row → Row} {outer inner : List Row} {P : Probe} {w : Nat} {O : Schema}
  (hP : probe c mk outer inner = some P)

include hP

theorem hits_inner {g : Row × List (Row × Value)} (hg : g ∈ P) {i : Row} (hi : i ∈ hits g.2) : i ∈ inner := by
  obtain ⟨m, hm, rfl⟩ := hits_mem hi
  exact (probe_mem hP g hg).2 m hm

theorem matchedRows_sound (hin : ∀ o ∈ outer, ∀ i ∈ inner, Value.checkRow (mk o i) O = true) :
    Conforms O (matchedRows mk P) := by
  intro x hx
  simp only [matchedRows, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨g, hg, i, hi, rfl⟩ := hx
  exact hin _ (probe_mem hP g hg).1 _ (hits_inner hP hg hi)

theorem preservedRows_sound (hin : ∀ o ∈ outer, ∀ i ∈ inner, Value.checkRow (mk o i) O = true)
    (hnull : ∀ o ∈ outer, Value.checkRow (mk o (nullRow w)) O = true) :
    Conforms O (preservedRows mk w P) := by
  intro x hx
  simp only [preservedRows, List.mem_flatMap] at hx
  obtain ⟨g, hg, hx⟩ := hx
  have ho := (probe_mem hP g hg).1
  cases hh : hits g.2 with
  | nil =>
      simp only [hh, List.mem_singleton] at hx; subst hx; exact hnull _ ho
  | cons i₀ is =>
      simp only [hh, List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [← hh] at hi
      exact hin _ ho _ (hits_inner hP hg hi)

theorem unmatchedRows_sound (hnull : ∀ o ∈ outer, Value.checkRow (mk o (nullRow w)) O = true) :
    Conforms O (unmatchedRows mk w P) := by
  intro x hx
  simp only [unmatchedRows, List.mem_map, List.mem_filter] at hx
  obtain ⟨g, ⟨hg, _⟩, rfl⟩ := hx
  exact hnull _ (probe_mem hP g hg).1

theorem semiRows_sound (ho : Conforms O outer) : Conforms O (semiRows P) := by
  intro x hx
  simp only [semiRows, List.mem_map, List.mem_filter] at hx
  obtain ⟨g, ⟨hg, _⟩, rfl⟩ := hx
  exact ho _ (probe_mem hP g hg).1

theorem antiRows_sound (ho : Conforms O outer) : Conforms O (antiRows P) := by
  intro x hx
  simp only [antiRows, List.mem_map, List.mem_filter] at hx
  obtain ⟨g, ⟨hg, _⟩, rfl⟩ := hx
  exact ho _ (probe_mem hP g hg).1

theorem singleRows_sound {out : List Row} (h : singleRows mk w P = some out)
    (hin : ∀ o ∈ outer, ∀ i ∈ inner, Value.checkRow (mk o i) O = true)
    (hnull : ∀ o ∈ outer, Value.checkRow (mk o (nullRow w)) O = true) : Conforms O out := by
  intro x hx
  obtain ⟨g, hg, hgx⟩ := mapM_mem h x hx
  have ho := (probe_mem hP g hg).1
  cases hh : hits g.2 with
  | nil => simp only [hh, Option.some.injEq] at hgx; subst hgx; exact hnull _ ho
  | cons i₀ is =>
      cases is with
      | nil =>
          simp only [hh, Option.some.injEq] at hgx; subst hgx
          exact hin _ ho _ (hits_inner hP hg (by simp [hh]))
      | cons => simp [hh] at hgx

theorem markRows_sound {a : Schema} (ho : Conforms a outer) :
    Conforms (a ++ [boolTy true]) (markRows P) := by
  intro x hx
  simp only [markRows, List.mem_map] at hx
  obtain ⟨g, hg, rfl⟩ := hx
  refine checkRow_append (ho _ (probe_mem hP g hg).1) ?_
  simp only [markValue]
  split
  · simp [Value.check, Prim.admits]
  · split <;> simp [Value.check, Prim.admits, Ty.nullable]

end JoinParts

theorem joinRows_sound {t : JoinType} {c : Expr} {a b : Schema} {ls rs out : List Row}
    (hl : Conforms a ls) (hr : Conforms b rs) (h : joinRows t c a.length b.length ls rs = some out) :
    Conforms (t.outputSchema a b) out := by
  -- the four ways of combining a left and a right record
  have rr : ∀ o ∈ ls, ∀ i ∈ rs, Value.checkRow (lr o i) (a ++ b) = true :=
    fun o ho i hi => checkRow_append (hl o ho) (hr i hi)
  have rn : ∀ o ∈ ls, ∀ i ∈ rs, Value.checkRow (lr o i) (a ++ Schema.nullable b) = true :=
    fun o ho i hi => checkRow_append (hl o ho) (checkRow_nullable (hr i hi))
  have nr : ∀ o ∈ rs, ∀ i ∈ ls, Value.checkRow (rl o i) (Schema.nullable a ++ b) = true :=
    fun o ho i hi => checkRow_append (checkRow_nullable (hl i hi)) (hr o ho)
  have nn : ∀ o ∈ ls, ∀ i ∈ rs, Value.checkRow (lr o i) (Schema.nullable a ++ Schema.nullable b) = true :=
    fun o ho i hi => checkRow_append (checkRow_nullable (hl o ho)) (checkRow_nullable (hr i hi))
  have rN : ∀ o ∈ ls, Value.checkRow (lr o (nullRow b.length)) (a ++ Schema.nullable b) = true :=
    fun o ho => checkRow_append (hl o ho) (checkRow_nullRow b)
  have Nr : ∀ o ∈ rs, Value.checkRow (rl o (nullRow a.length)) (Schema.nullable a ++ b) = true :=
    fun o ho => checkRow_append (checkRow_nullRow a) (hr o ho)
  have nN : ∀ o ∈ ls, Value.checkRow (lr o (nullRow b.length))
      (Schema.nullable a ++ Schema.nullable b) = true :=
    fun o ho => checkRow_append (checkRow_nullable (hl o ho)) (checkRow_nullRow b)
  have Nn : ∀ o ∈ rs, Value.checkRow (rl o (nullRow a.length))
      (Schema.nullable a ++ Schema.nullable b) = true :=
    fun o ho => checkRow_append (checkRow_nullRow a) (checkRow_nullable (hr o ho))
  cases t <;> simp only [joinRows, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  case inner => obtain ⟨P, hP, rfl⟩ := h; exact matchedRows_sound hP rr
  case left => obtain ⟨P, hP, rfl⟩ := h; exact preservedRows_sound hP rn rN
  case right => obtain ⟨P, hP, rfl⟩ := h; exact preservedRows_sound hP nr Nr
  case outer =>
    cases hpl : probe c lr ls rs <;> cases hpr : probe c rl rs ls <;>
      simp only [hpl, hpr, reduceCtorEq, Option.some.injEq] at h
    subst h
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact preservedRows_sound hpl nn nN x hx
    · exact unmatchedRows_sound hpr Nn x hx
  case leftSemi => obtain ⟨P, hP, rfl⟩ := h; exact semiRows_sound hP hl
  case rightSemi => obtain ⟨P, hP, rfl⟩ := h; exact semiRows_sound hP hr
  case leftAnti => obtain ⟨P, hP, rfl⟩ := h; exact antiRows_sound hP hl
  case rightAnti => obtain ⟨P, hP, rfl⟩ := h; exact antiRows_sound hP hr
  case leftSingle => obtain ⟨P, hP, h⟩ := h; exact singleRows_sound hP h rn rN
  case rightSingle => obtain ⟨P, hP, h⟩ := h; exact singleRows_sound hP h nr Nr
  case leftMark => obtain ⟨P, hP, rfl⟩ := h; exact markRows_sound hP hl
  case rightMark => obtain ⟨P, hP, rfl⟩ := h; exact markRows_sound hP hr

/-! ## Set operations -/

theorem outputNulls_length {op : SetOp} {sp : Schema} {sss : List Schema}
    (hlen : ∀ s ∈ sss, s.length = sp.length) : (op.outputNulls sp sss).length = sp.length := by
  cases op <;> simp [SetOp.outputNulls, anyNulls_length hlen, allNulls_length hlen]

theorem setRows_sound {op : SetOp} {sp : Schema} {sss : List Schema} {ps : List Row}
    {rss : List (List Row)} (hp : Conforms sp ps) (hss : Forall2 Conforms sss rss)
    (hcompat : ∀ s ∈ sss, compatible sp s = true) :
    Conforms (op.outputSchema sp sss) (setRows op ps rss) := by
  have hlen : ∀ s ∈ sss, s.length = sp.length := fun s hs => (compatible_length (hcompat s hs)).symm
  have hOlen := outputNulls_length (op := op) hlen
  have hO : compatible sp (op.outputSchema sp sss) = true := compatible_zipWith hOlen
  have hnulls : Schema.nulls (op.outputSchema sp sss) = op.outputNulls sp sss := nulls_zipWith hOlen
  -- a record conforming to some input schema conforms to the output if its nulls are covered
  have transfer : ∀ {x : Row} {s : Schema}, Value.checkRow x s = true → compatible sp s = true →
      maskLe (nullMask x) (op.outputNulls sp sss) = true →
      Value.checkRow x (op.outputSchema sp sss) = true := fun hx hs hm =>
    checkRow_transfer hx (compatible_trans (compatible_symm hs) hO) (hnulls ▸ hm)
  have hspl : (Schema.nulls sp).length = sp.length := Schema.nulls_length sp
  have hany : (anyNulls sp.length sss).length = sp.length := anyNulls_length hlen
  have hmlen : ∀ {x : Row}, Value.checkRow x sp = true → (nullMask x).length = sp.length := fun hx => by
    simp [nullMask, checkRow_length hx]
  intro x hx
  -- records found in some secondary input conform to that input's schema
  have fromSecondary : ∀ rows ∈ rss, x ∈ rows → ∃ s ∈ sss, Value.checkRow x s = true := fun rows hr hxr => by
    obtain ⟨s, hs, h⟩ := hss.exists_left rows hr
    exact ⟨s, hs, h x hxr⟩
  cases op
  case unionDistinct | unionAll =>
    rcases mem_union (by simp) hx with hxp | ⟨rows, hr, hxr⟩
    · have := hp x hxp
      exact transfer this (compatible_refl sp) (maskLe_or_left (maskLe_nulls this) (by omega))
    · obtain ⟨s, hs, hxs⟩ := fromSecondary rows hr hxr
      exact transfer hxs (hcompat s hs)
        (maskLe_or_right (maskLe_anyNulls hlen hs (maskLe_nulls hxs)) (by omega))
  case intersectionPrimary =>
    have hxp := hp x (mem_setRows_primary (by simp) hx)
    obtain ⟨rows, hr, hxr⟩ := mem_intersectionPrimary hx
    obtain ⟨s, hs, hxs⟩ := fromSecondary rows hr hxr
    exact transfer hxp (compatible_refl sp)
      (maskLe_and (maskLe_nulls hxp) (maskLe_anyNulls hlen hs (maskLe_nulls hxs)))
  case intersectionMultiset | intersectionMultisetAll =>
    have hxp := hp x (mem_setRows_primary (by simp) hx)
    have hall := mem_intersectionMultiset (by simp) hx
    refine transfer hxp (compatible_refl sp) (maskLe_and (maskLe_nulls hxp) (maskLe_allNulls (hmlen hxp) ?_))
    intro s hs
    obtain ⟨rows, hr, h⟩ := hss.exists_right s hs
    exact maskLe_nulls (h x (hall rows hr))
  case minusPrimary | minusPrimaryAll | minusMultiset =>
    have hxp := hp x (mem_setRows_primary (by simp) hx)
    exact transfer hxp (compatible_refl sp) (maskLe_nulls hxp)

/-! ## Fetch -/

theorem fetchRows_sub {off : Nat} {cnt : Option Nat} {rows : List Row} :
    ∀ x ∈ fetchRows off cnt rows, x ∈ rows := by
  intro x hx
  cases cnt with
  | none => exact List.mem_of_mem_drop hx
  | some c => exact List.mem_of_mem_drop (List.mem_of_mem_take hx)

/-! ## Aggregate -/

theorem insertGroup_inv {KP : List Value → Prop} {RP : Row → Prop} {k : List Value} {r : Row}
    (hk : KP k) (hr : RP r) :
    ∀ {gs : Groups}, (∀ g ∈ gs, KP g.1 ∧ ∀ x ∈ g.2, RP x) →
      ∀ g ∈ insertGroup k r gs, KP g.1 ∧ ∀ x ∈ g.2, RP x
  | [], _, g, hg => by
      simp only [insertGroup, List.mem_singleton] at hg; subst hg
      exact ⟨hk, by simpa using hr⟩
  | g₀ :: gs, h, g, hg => by
      simp only [insertGroup] at hg
      split at hg
      · rcases List.mem_cons.1 hg with rfl | hg
        · have := h g₀ (by simp)
          exact ⟨this.1, fun x hx => (List.mem_cons.1 hx).elim (· ▸ hr) (this.2 x)⟩
        · exact h g (List.mem_cons_of_mem _ hg)
      · rcases List.mem_cons.1 hg with rfl | hg
        · exact h _ (by simp)
        · exact insertGroup_inv hk hr (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) g hg

theorem groupBy_inv {KP : List Value → Prop} {RP : Row → Prop} :
    ∀ {es : List (List Value × Row)}, (∀ e ∈ es, KP e.1 ∧ RP e.2) →
      ∀ g ∈ groupBy es, KP g.1 ∧ ∀ x ∈ g.2, RP x
  | [], _, g, hg => by simp [groupBy] at hg
  | e :: es, h, g, hg => by
      have he := h e (by simp)
      exact insertGroup_inv he.1 he.2
        (groupBy_inv fun e' he' => h e' (List.mem_cons_of_mem _ he')) g hg

theorem maskLe_map {β : Type} {f g : β → Bool} :
    ∀ {l : List β}, (∀ x ∈ l, f x = true → g x = true) → maskLe (l.map f) (l.map g) = true
  | [], _ => rfl
  | x :: l, h => by
      simp only [List.map_cons, maskLe, Bool.and_eq_true]
      refine ⟨?_, maskLe_map fun y hy => h y (List.mem_cons_of_mem _ hy)⟩
      have := h x (by simp)
      cases hfx : f x <;> simp_all

theorem maskLe_everyFlags {n : Nat} {sets : List (List Nat)} {gs : List Nat} (hgs : gs ∈ sets) :
    maskLe (everyFlags n sets) (setFlags n gs) = true :=
  maskLe_map fun j _ h => by
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    simpa using h gs hgs

theorem checkRow_maskKey : ∀ {every flags : List Bool} {vals : Row} {tys : Schema},
    maskLe every flags = true → Value.checkRow vals tys = true → every.length = tys.length →
    Value.checkRow (maskKey flags vals) (groupingSchema every tys) = true
  | [], [], [], [], _, _, _ => rfl
  | e :: every, f :: flags, v :: vals, t :: tys, hm, hv, hl => by
      simp only [maskLe, Bool.and_eq_true] at hm
      simp only [checkRow_cons_cons, Bool.and_eq_true] at hv
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [maskKey, groupingSchema, List.zipWith_cons_cons, checkRow_cons_cons, Bool.and_eq_true]
      refine ⟨?_, checkRow_maskKey hm.2 hv.2 hl⟩
      cases e <;> cases f <;> simp_all [check_weaken]
  | [], _ :: _, _, _, hm, _, _ | _ :: _, [], _, _, hm, _, _ => by simp [maskLe] at hm
  | [], [], _, _ :: _, _, _, hl | _ :: _, _ :: _, _, [], _, _, hl => by simp at hl
  | [], [], _ :: _, [], _, hv, _ | _ :: _, _ :: _, [], _ :: _, _, hv, _ => by simp at hv

theorem checkRow_nullRow_grouping : ∀ {every : List Bool} {tys : Schema}, (∀ f ∈ every, f = false) →
    every.length = tys.length → Value.checkRow (nullRow tys.length) (groupingSchema every tys) = true
  | [], [], _, _ => rfl
  | e :: every, t :: tys, h, hl => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have he : e = false := h e (by simp)
      subst he
      have := checkRow_nullRow_grouping (fun f hf => h f (List.mem_cons_of_mem _ hf)) hl
      simp_all [nullRow, groupingSchema, List.replicate_succ]
  | [], _ :: _, _, hl | _ :: _, [], _, hl => by simp at hl

theorem countValue_check {n : Nat} {v : Value} (h : countValue n = some v) :
    Value.check v (.prim .i64 false) = true := by
  simp only [countValue] at h
  split at h
  · cases h
    simp only [Value.check, Prim.admits, Int.inBits, Bool.and_eq_true, decide_eq_true_eq]
    simp only [i64Max] at *
    omega
  · cases h

theorem foldl_pick_mem (f : Value → Value → Bool) :
    ∀ (acc : Value) (vs : List Value), vs.foldl (fun a x => if f a x then a else x) acc ∈ acc :: vs
  | acc, [] => by simp
  | acc, x :: vs => by
      simp only [List.foldl_cons]
      split
      · rcases List.mem_cons.1 (foldl_pick_mem f acc vs) with h | h
        · rw [h]; simp
        · simp [h]
      · exact List.mem_cons_of_mem _ (foldl_pick_mem f x vs)

theorem extreme_mem (b : Bool) : ∀ vs : List Value, extreme b vs = .null ∨ extreme b vs ∈ vs
  | [] => by simp [extreme]
  | v :: vs => Or.inr (foldl_pick_mem _ v vs)

theorem sumValue_check {vs : List Value} {v : Value} (h : sumValue vs = some v) :
    Value.check v (.prim .i64 true) = true := by
  simp only [sumValue] at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; simpa [Value.check, Prim.admits]
    · cases h

theorem Measure.eval_sound {s : Schema} {rows : List Row} (hrows : Conforms s rows) :
    ∀ {m : Measure} {t : Ty} {v : Value}, m.typeOf s = some t → m.eval rows = some v →
      Value.check v t = true
  | .countStar, t, v, ht, hv => by
      simp only [Measure.typeOf, Option.some.injEq] at ht; subst ht
      exact countValue_check hv
  | .count e, t, v, ht, hv => by
      simp only [Measure.typeOf, Option.map_eq_some_iff] at ht
      obtain ⟨_, _, rfl⟩ := ht
      simp only [Measure.eval, Option.bind_eq_some_iff] at hv
      obtain ⟨_, _, hv⟩ := hv
      exact countValue_check hv
  | .sum e, t, v, ht, hv => by
      simp only [Measure.typeOf] at ht
      split at ht
      · split at ht
        · cases ht
          simp only [Measure.eval, Option.bind_eq_some_iff] at hv
          obtain ⟨_, _, hv⟩ := hv
          exact sumValue_check hv
        · cases ht
      · cases ht
  | .min e, t, v, ht, hv | .max e, t, v, ht, hv => by
      simp only [Measure.typeOf] at ht
      split at ht
      · rename_i p n hty
        cases ht
        simp only [Measure.eval, Option.map_eq_some_iff] at hv
        obtain ⟨vs, hvs, rfl⟩ := hv
        rcases extreme_mem _ (nonNull vs) with h | h
        · rw [h]; rfl
        · simp only [nonNull, List.mem_filter, bne_iff_ne, ne_eq] at h
          obtain ⟨r, hr, hrv⟩ := mapM_mem hvs _ h.1
          obtain ⟨v', hv', hc⟩ := Expr.eval_sound (hrows r hr) hty
          rw [hrv] at hv'; cases hv'
          exact check_weaken hc
      · cases ht

theorem measures_sound {s : Schema} {rows : List Row} (hrows : Conforms s rows) :
    ∀ {ms : List Measure} {ts : Schema} {vs : Row}, ms.mapM (Measure.typeOf s) = some ts →
      ms.mapM (Measure.eval rows) = some vs → Value.checkRow vs ts = true
  | [], ts, vs, h₁, h₂ => by simp at h₁ h₂; subst h₁ h₂; rfl
  | m :: ms, ts, vs, h₁, h₂ => by
      obtain ⟨t, ts', ht, hts, rfl⟩ := mapM_cons_eq_some.1 h₁
      obtain ⟨v, vs', hv, hvs, rfl⟩ := mapM_cons_eq_some.1 h₂
      simp [Measure.eval_sound hrows ht hv, measures_sound hrows hts hvs]

section Aggregate
variable {s : Schema} {gtys mtys : Schema} {sets : List (List Nat)} {measures : List Measure}
  {entries : List (List Value × Row)}

/-- The output schema of an aggregate, as derived by `aggregateSchema`. -/
abbrev aggOut (gtys mtys : Schema) (sets : List (List Nat)) : Schema :=
  aggregateOutput gtys.length sets gtys mtys

theorem setTag_sound {k : Nat} (hk : k < sets.length) (hsets : sets.length ≤ i32Max) :
    Value.checkRow (if decide (1 < sets.length) = true then [Value.int k] else [])
      (if 1 < sets.length then [.prim .i32 false] else []) = true := by
  by_cases h : 1 < sets.length
  · simp only [h, decide_true, ite_true, checkRow_cons_cons, checkRow_nil_nil, Bool.and_true]
    simp only [Value.check, Prim.admits, Int.inBits, Bool.and_eq_true, decide_eq_true_eq]
    simp only [i32Max] at hsets
    omega
  · simp [h]

theorem aggregateSet_sound
    (hentries : ∀ e ∈ entries, Value.checkRow e.1 gtys = true ∧ Value.checkRow e.2 s = true)
    (hm : measures.mapM (Measure.typeOf s) = some mtys) {gs : List Nat} {k : Nat} {out : List Row}
    (hgs : gs ∈ sets) (hk : k < sets.length) (hsets : sets.length ≤ i32Max)
    (h : aggregateSet gtys.length measures (decide (1 < sets.length)) entries k gs = some out) :
    Conforms (aggOut gtys mtys sets) out := by
  have hlen : (everyFlags gtys.length sets).length = gtys.length := by simp [everyFlags]
  -- every group has a conforming key and conforming members
  have hgroups : ∀ g ∈ (match gs with
      | [] => [(nullRow gtys.length, entries.map (·.2))]
      | _ :: _ => groupBy (entries.map fun e => (maskKey (setFlags gtys.length gs) e.1, e.2)) : Groups),
      Value.checkRow g.1 (groupingSchema (everyFlags gtys.length sets) gtys) = true ∧
        Conforms s g.2 := by
    cases gs with
    | nil =>
        intro g hg
        simp only [List.mem_singleton] at hg; subst hg
        refine ⟨checkRow_nullRow_grouping (fun f hf => ?_) hlen, fun x hx => ?_⟩
        · simp only [everyFlags, List.mem_map] at hf
          obtain ⟨j, _, rfl⟩ := hf
          simp only [List.all_eq_false]
          exact ⟨[], hgs, by simp⟩
        · simp only [List.mem_map] at hx
          obtain ⟨e, he, rfl⟩ := hx
          exact (hentries e he).2
    | cons j js =>
        intro g hg
        refine groupBy_inv (KP := fun k => Value.checkRow k
            (groupingSchema (everyFlags gtys.length sets) gtys) = true)
          (RP := fun x => Value.checkRow x s = true) (fun e he => ?_) g hg
        simp only [List.mem_map] at he
        obtain ⟨e', he', rfl⟩ := he
        exact ⟨checkRow_maskKey (maskLe_everyFlags hgs) (hentries e' he').1 hlen, (hentries e' he').2⟩
  intro x hx
  simp only [aggregateSet] at h
  obtain ⟨g, hg, hgx⟩ := mapM_mem h x hx
  simp only [Option.map_eq_some_iff] at hgx
  obtain ⟨vs, hvs, rfl⟩ := hgx
  have hg' := hgroups g hg
  exact checkRow_append (checkRow_append hg'.1 (measures_sound hg'.2 hm hvs)) (setTag_sound hk hsets)

theorem aggregateSets_sound
    (hentries : ∀ e ∈ entries, Value.checkRow e.1 gtys = true ∧ Value.checkRow e.2 s = true)
    (hm : measures.mapM (Measure.typeOf s) = some mtys) (hsets : sets.length ≤ i32Max) :
    ∀ (k : Nat) (rest : List (List Nat)) {out : List Row}, (∀ gs ∈ rest, gs ∈ sets) →
      k + rest.length ≤ sets.length →
      aggregateSets gtys.length measures (decide (1 < sets.length)) entries k rest = some out →
      Conforms (aggOut gtys mtys sets) out
  | k, [], out, _, _, h => by
      simp only [aggregateSets, Option.some.injEq] at h; subst h; intro x hx; simp at hx
  | k, gs :: rest, out, hsub, hk, h => by
      simp only [aggregateSets] at h
      cases ha : aggregateSet gtys.length measures (decide (1 < sets.length)) entries k gs <;>
        cases hb : aggregateSets gtys.length measures (decide (1 < sets.length)) entries (k + 1) rest <;>
        simp only [ha, hb, reduceCtorEq, Option.some.injEq] at h
      subst h
      simp only [List.length_cons] at hk
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact aggregateSet_sound hentries hm (hsub gs (by simp)) (by omega) hsets ha x hx
      · exact aggregateSets_sound hentries hm hsets (k + 1) rest
          (fun g hg => hsub g (List.mem_cons_of_mem _ hg)) (by omega) hb x hx

end Aggregate

theorem aggregateRows_sound {s out' : Schema} {gexprs : List Expr} {sets : List (List Nat)}
    {measures : List Measure} {rows out : List Row} (hrows : Conforms s rows)
    (hs : aggregateSchema s gexprs sets measures = some out')
    (h : aggregateRows gexprs sets measures rows = some out) : Conforms out' out := by
  cases hg : gexprs.mapM (Expr.typeOf s) <;> cases hm : measures.mapM (Measure.typeOf s) <;>
    simp only [aggregateSchema, hg, hm, reduceCtorEq] at hs
  rename_i gtys mtys
  split at hs
  · rename_i hc
    cases hs
    simp only [aggregateValid, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hlen : gexprs.length = gtys.length := (mapM_length hg).symm
    simp only [aggregateRows, Option.bind_eq_some_iff] at h
    obtain ⟨entries, hentries, h⟩ := h
    have hent : ∀ e ∈ entries, Value.checkRow e.1 gtys = true ∧ Value.checkRow e.2 s = true := by
      intro e he
      obtain ⟨r, hr, hre⟩ := mapM_mem hentries e he
      simp only [Option.map_eq_some_iff] at hre
      obtain ⟨vals, hvals, rfl⟩ := hre
      exact ⟨evalAll_sound (hrows r hr) hg hvals, hrows r hr⟩
    rw [hlen] at h
    have := aggregateSets_sound hent hm hc.1.2 0 (normalizeSets sets) (fun _ h => h) (by omega) h
    simpa [hlen] using this
  · cases hs

/-! ## Window -/

theorem frameRows_conforms {s : Schema} {f : WindowRelFunction} {ds : List SortDirection}
    {part : List WindowEntry} {pos : Nat} {cur : WindowEntry} {rows : List Row}
    (hpart : ∀ e ∈ part, Value.checkRow e.row s = true) (h : f.frameRows ds part pos cur = some rows) :
    Conforms s rows := by
  simp only [WindowRelFunction.frameRows] at h
  split at h
  · cases h
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    exact hpart e ((frameFrom_sublist ds _ _ 0 part).subset he)
  · cases h

theorem WindowRelFunction.eval_sound {s : Schema} {sorts : List SortField} {ds : List SortDirection}
    {part : List WindowEntry} {pos : Nat} {cur : WindowEntry} {f : WindowRelFunction} {t : Ty}
    {v : Value} (hpart : ∀ e ∈ part, Value.checkRow e.row s = true)
    (ht : f.typeOf s sorts = some t) (hv : f.eval ds part pos cur = some v) : Value.check v t = true := by
  simp only [WindowRelFunction.typeOf] at ht
  split at ht
  · cases hfn : f.fn <;>
      simp only [WindowRelFunction.eval, hfn, Option.bind_eq_some_iff] at hv <;>
      simp only [WindowFn.typeOf, hfn, Option.some.injEq, Option.map_eq_some_iff] at ht
    case rowNumber | rank | denseRank => subst ht; exact check_weaken (countValue_check hv)
    case aggregate m =>
      obtain ⟨rows, hrows, hv⟩ := hv
      exact Measure.eval_sound (frameRows_conforms hpart hrows) ht hv
    case firstValue e =>
      obtain ⟨t₀, ht₀, rfl⟩ := ht
      obtain ⟨rows, hrows, hv⟩ := hv
      cases rows with
      | nil => cases hv; simp
      | cons r _ =>
          obtain ⟨v', hv', hc⟩ :=
            Expr.eval_sound (frameRows_conforms hpart hrows r (by simp)) ht₀
          simp only at hv
          rw [hv] at hv'; cases hv'
          exact check_weaken hc
    case lastValue e =>
      obtain ⟨t₀, ht₀, rfl⟩ := ht
      obtain ⟨rows, hrows, hv⟩ := hv
      cases hl : rows.getLast? with
      | none => simp only [hl, Option.some.injEq] at hv; subst hv; simp
      | some r =>
          simp only [hl] at hv
          obtain ⟨v', hv', hc⟩ :=
            Expr.eval_sound (frameRows_conforms hpart hrows r (List.mem_of_getLast? hl)) ht₀
          rw [hv] at hv'; cases hv'
          exact check_weaken hc
  · cases ht

theorem windowFns_sound {s : Schema} {sorts : List SortField} {ds : List SortDirection}
    {part : List WindowEntry} {pos : Nat} {cur : WindowEntry}
    (hpart : ∀ e ∈ part, Value.checkRow e.row s = true) :
    ∀ {fs : List WindowRelFunction} {ts : Schema} {vs : Row},
      fs.mapM (WindowRelFunction.typeOf s sorts) = some ts →
      fs.mapM (WindowRelFunction.eval ds part pos cur) = some vs → Value.checkRow vs ts = true
  | [], ts, vs, h₁, h₂ => by simp at h₁ h₂; subst h₁ h₂; rfl
  | f :: fs, ts, vs, h₁, h₂ => by
      obtain ⟨t, ts', ht, hts, rfl⟩ := mapM_cons_eq_some.1 h₁
      obtain ⟨v, vs', hv, hvs, rfl⟩ := mapM_cons_eq_some.1 h₂
      simp [WindowRelFunction.eval_sound hpart ht hv, windowFns_sound hpart hts hvs]

theorem windowRows_sound {s out' : Schema} {fs : List WindowRelFunction} {parts : List Expr}
    {sorts : List SortField} {rows out : List Row} (hrows : Conforms s rows)
    (hs : windowSchema s fs parts sorts = some out') (h : windowRows fs parts sorts rows = some out) :
    Conforms out' out := by
  simp only [windowSchema] at hs
  split at hs
  · simp only [Option.map_eq_some_iff] at hs
    obtain ⟨ts, hts, rfl⟩ := hs
    simp only [windowRows, Option.bind_eq_some_iff] at h
    obtain ⟨es, hes, h⟩ := h
    have hentry : ∀ e ∈ es, Value.checkRow e.row s = true := fun e he =>
      hrows _ (windowEntries_rows hes ▸ List.mem_map_of_mem he)
    intro x hx
    obtain ⟨cur, hcur, hx⟩ := mapM_mem h x hx
    simp only [windowRow, Option.map_eq_some_iff] at hx
    obtain ⟨vs, hvs, rfl⟩ := hx
    exact checkRow_append (hentry cur hcur)
      (windowFns_sound (fun e he => hentry e (mem_partitionOf.1 he).1) hts hvs)
  · cases hs

/-! ## The main theorem -/

mutual
/-- **Schema soundness.** Every record produced by a valid relation conforms to
the relation's derived output schema. -/
theorem Rel.eval_sound : ∀ (r : Rel) {s : Schema} {out : List Row}, r.schema = some s →
    r.eval = some out → Conforms s out
  | .read base flt values emit, s, out, hs, he => by
      simp only [Rel.schema] at hs
      split at hs
      · rename_i hc
        simp only [Bool.and_eq_true, List.all_eq_true] at hc
        simp only [Rel.eval, Option.bind_eq_some_iff] at he
        obtain ⟨rows, hsel, hemit⟩ := he
        exact emitRows_sound hs (fun x hx => hc.1.2 x (optSelect_sub hsel x hx)) hemit
      · cases hs
  | .filter input c emit, s, out, hs, he => by
      cases hin : input.schema <;> simp only [Rel.schema, hin, reduceCtorEq] at hs
      rename_i s₀
      split at hs
      · simp only [Rel.eval, Option.bind_eq_some_iff] at he
        obtain ⟨sel, ⟨rows, hrows, hsel⟩, hemit⟩ := he
        have := Rel.eval_sound input hin hrows
        exact emitRows_sound hs (fun x hx => this x (selectRows_sub hsel x hx)) hemit
      · cases hs
  | .project input es emit, s, out, hs, he => by
      cases hin : input.schema <;> simp only [Rel.schema, hin, reduceCtorEq] at hs
      rename_i s₀
      cases hts : es.mapM (Expr.typeOf s₀) <;> simp only [hts, reduceCtorEq] at hs
      rename_i ts
      split at hs
      · cases hs
      · simp only [Rel.eval, Option.bind_eq_some_iff] at he
        obtain ⟨proj, ⟨rows, hrows, hproj⟩, hemit⟩ := he
        exact emitRows_sound hs (projectRows_sound (Rel.eval_sound input hin hrows) hts hproj) hemit
  | .cross l r emit, s, out, hs, he => by
      cases hla : l.schema <;> cases hrb : r.schema <;>
        simp only [Rel.schema, hla, hrb, reduceCtorEq] at hs
      cases hl : l.eval <;> cases hr : r.eval <;> simp only [Rel.eval, hl, hr, reduceCtorEq] at he
      exact emitRows_sound hs
        (crossRows_sound (Rel.eval_sound l hla hl) (Rel.eval_sound r hrb hr)) he
  | .join l r c post t emit, s, out, hs, he => by
      cases hla : l.schema <;> cases hrb : r.schema <;>
        simp only [Rel.schema, hla, hrb, reduceCtorEq] at hs
      rename_i a b
      split at hs
      · cases hl : l.eval <;> cases hr : r.eval <;>
          simp only [Rel.eval, hl, hr, hla, hrb, reduceCtorEq, Option.bind_eq_some_iff] at he
        obtain ⟨filtered, ⟨direct, hj, hsel⟩, hemit⟩ := he
        have hdirect := joinRows_sound (Rel.eval_sound l hla hl) (Rel.eval_sound r hrb hr) hj
        exact emitRows_sound hs (fun x hx => hdirect x (optSelect_sub hsel x hx)) hemit
      · cases hs
  | .set op p ss emit, s, out, hs, he => by
      cases hp : p.schema <;> cases hss : Rel.schemas ss <;>
        simp only [Rel.schema, hp, hss, reduceCtorEq] at hs
      rename_i sp sss
      split at hs
      · rename_i hc
        simp only [Bool.and_eq_true, List.all_eq_true] at hc
        cases hpe : p.eval <;> cases hse : Rel.evals ss <;>
          simp only [Rel.eval, hpe, hse, reduceCtorEq] at he
        exact emitRows_sound hs
          (setRows_sound (Rel.eval_sound p hp hpe) (Rel.evals_sound ss hss hse) hc.2) he
      · cases hs
  | .fetch input off cnt emit, s, out, hs, he => by
      cases hin : input.schema <;> simp only [Rel.schema, hin, reduceCtorEq] at hs
      simp only [Rel.eval, Option.bind_eq_some_iff] at he
      obtain ⟨rows, hrows, hemit⟩ := he
      have := Rel.eval_sound input hin hrows
      exact emitRows_sound hs (fun x hx => this x (fetchRows_sub x hx)) hemit
  | .sort input sorts emit, s, out, hs, he => by
      cases hin : input.schema <;> simp only [Rel.schema, hin, reduceCtorEq] at hs
      split at hs
      · simp only [Rel.eval, Option.bind_eq_some_iff] at he
        obtain ⟨sorted, ⟨rows, hrows, hsort⟩, hemit⟩ := he
        have := Rel.eval_sound input hin hrows
        exact emitRows_sound hs
          (fun x hx => this x ((sortRows_perm hsort).mem_iff.1 hx)) hemit
      · cases hs
  | .aggregate input gexprs sets measures emit, s, out, hs, he => by
      cases hin : input.schema <;> simp only [Rel.schema, hin, reduceCtorEq] at hs
      simp only [Option.bind_eq_some_iff] at hs
      obtain ⟨direct, hdirect, hs⟩ := hs
      simp only [Rel.eval, Option.bind_eq_some_iff] at he
      obtain ⟨agg, ⟨rows, hrows, hagg⟩, hemit⟩ := he
      exact emitRows_sound hs
        (aggregateRows_sound (Rel.eval_sound input hin hrows) hdirect hagg) hemit
  | .window input fs parts sorts emit, s, out, hs, he => by
      cases hin : input.schema <;> simp only [Rel.schema, hin, reduceCtorEq] at hs
      simp only [Option.bind_eq_some_iff] at hs
      obtain ⟨direct, hdirect, hs⟩ := hs
      simp only [Rel.eval, Option.bind_eq_some_iff] at he
      obtain ⟨win, ⟨rows, hrows, hwin⟩, hemit⟩ := he
      exact emitRows_sound hs
        (windowRows_sound (Rel.eval_sound input hin hrows) hdirect hwin) hemit

theorem Rel.evals_sound : ∀ (rs : List Rel) {sss : List Schema} {rss : List (List Row)},
    Rel.schemas rs = some sss → Rel.evals rs = some rss → Forall2 Conforms sss rss
  | [], sss, rss, hs, he => by
      simp only [Rel.schemas, Option.some.injEq] at hs
      simp only [Rel.evals, Option.some.injEq] at he
      subst hs he; exact .nil
  | r :: rs, sss, rss, hs, he => by
      cases h₁ : r.schema <;> cases h₂ : Rel.schemas rs <;>
        simp only [Rel.schemas, h₁, h₂, reduceCtorEq, Option.some.injEq] at hs
      cases h₃ : r.eval <;> cases h₄ : Rel.evals rs <;>
        simp only [Rel.evals, h₃, h₄, reduceCtorEq, Option.some.injEq] at he
      subst hs he
      exact .cons (Rel.eval_sound r h₁ h₃) (Rel.evals_sound rs h₂ h₄)
end

/-- Corollary: every produced record has exactly as many fields as the schema. -/
theorem Rel.eval_width {r : Rel} {s : Schema} {out : List Row} (hs : r.schema = some s)
    (he : r.eval = some out) : ∀ x ∈ out, x.length = s.length :=
  fun x hx => checkRow_length (Rel.eval_sound r hs he x hx)

end Substrait
