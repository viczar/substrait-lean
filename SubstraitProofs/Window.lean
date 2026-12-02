-- SPDX-License-Identifier: Apache-2.0
import SubstraitProofs.ExprSound
import SubstraitProofs.Sort

/-!
# Window functions

Frame semantics of `site/docs/expressions/window_functions.md`, proven for the
`ConsistentPartitionWindowRel` model:

* a window relation returns every input record once, in input order, extended
  by one value per function;
* a frame never crosses a partition boundary, and lists its records in
  partition order;
* `ROWS` bounds are mathematical row positions intersected with the partition
  (no clamping), so `CurrentRow` is exactly the current record;
* `RANGE` frames depend only on ordering keys: they are closed under peers,
  invariant under any reordering of peers, and `CurrentRow` is the peer group;
* `RANGE` offsets select an interval of ordering values in the direction of the
  ordering, never include `null` ordering values when the current value is not
  `null`, and fall back to `CurrentRow` when it is;
* a zero offset is `CurrentRow` in both modes;
* peers share their `rank` and `dense_rank`, and `dense_rank ≤ rank`.
-/

namespace Substrait

/-! ## Entries -/

section Entries
variable {parts : List Expr} {sorts : List SortField}

theorem windowEntries_cons {i : Nat} {r : Row} {rs : List Row} {es : List WindowEntry}
    (h : windowEntries parts sorts i (r :: rs) = some es) :
    ∃ p o es', parts.mapM (Expr.eval r) = some p ∧
      sorts.mapM (fun f : SortField => f.expr.eval r) = some o ∧
      windowEntries parts sorts (i + 1) rs = some es' ∧ es = ⟨i, p, o, r⟩ :: es' := by
  simp only [windowEntries] at h
  cases h₁ : parts.mapM (Expr.eval r) <;>
    cases h₂ : sorts.mapM (fun f : SortField => f.expr.eval r) <;>
    cases h₃ : windowEntries parts sorts (i + 1) rs <;>
    simp only [h₁, h₂, h₃, reduceCtorEq, Option.some.injEq] at h
  exact ⟨_, _, _, rfl, rfl, rfl, h.symm⟩

/-- The entries are the input records, in input order. -/
theorem windowEntries_rows : ∀ {i : Nat} {rows : List Row} {es : List WindowEntry},
    windowEntries parts sorts i rows = some es → es.map (·.row) = rows
  | _, [], es, h => by simp only [windowEntries, Option.some.injEq] at h; subst h; rfl
  | _, _ :: _, _, h => by
      obtain ⟨_, _, _, _, _, hes, rfl⟩ := windowEntries_cons h
      simp [windowEntries_rows hes]

/-- Each entry carries the partition and ordering keys of its record. -/
theorem windowEntries_keys : ∀ {i : Nat} {rows : List Row} {es : List WindowEntry},
    windowEntries parts sorts i rows = some es → ∀ e ∈ es,
      parts.mapM (Expr.eval e.row) = some e.pkey ∧
        sorts.mapM (fun f : SortField => f.expr.eval e.row) = some e.okey
  | _, [], es, h, e, he => by
      simp only [windowEntries, Option.some.injEq] at h; subst h; simp at he
  | _, _ :: _, _, h, e, he => by
      obtain ⟨_, _, _, hp, ho, hes, rfl⟩ := windowEntries_cons h
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨hp, ho⟩
      · exact windowEntries_keys hes e he

theorem windowEntries_idx_ge : ∀ {i : Nat} {rows : List Row} {es : List WindowEntry},
    windowEntries parts sorts i rows = some es → ∀ e ∈ es, i ≤ e.idx
  | _, [], es, h, e, he => by
      simp only [windowEntries, Option.some.injEq] at h; subst h; simp at he
  | i, _ :: _, _, h, e, he => by
      obtain ⟨_, _, _, _, _, hes, rfl⟩ := windowEntries_cons h
      rcases List.mem_cons.1 he with rfl | he
      · exact Nat.le_refl i
      · exact Nat.le_of_succ_le (windowEntries_idx_ge hes e he)

/-- Input positions identify entries. -/
theorem windowEntries_idx_inj : ∀ {i : Nat} {rows : List Row} {es : List WindowEntry},
    windowEntries parts sorts i rows = some es → ∀ e ∈ es, ∀ e' ∈ es, e.idx = e'.idx → e = e'
  | _, [], es, h, e, he, _, _, _ => by
      simp only [windowEntries, Option.some.injEq] at h; subst h; simp at he
  | i, _ :: _, _, h, e, he, e', he', hidx => by
      obtain ⟨_, _, _, _, _, hes, rfl⟩ := windowEntries_cons h
      have hge := windowEntries_idx_ge hes
      rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
      · rfl
      · have := hge e' he'; simp at hidx; omega
      · have := hge e he; simp at hidx; omega
      · exact windowEntries_idx_inj hes e he e' he' hidx

end Entries

/-! ## Output records -/

theorem mapM_windowRow {fs : List WindowRelFunction} {ds : List SortDirection}
    {es : List WindowEntry} : ∀ {l : List WindowEntry} {out : List Row},
    l.mapM (windowRow fs ds es) = some out →
      ∃ vss : List Row, out = List.zipWith (· ++ ·) (l.map (·.row)) vss ∧
        vss.length = l.length ∧ ∀ vs ∈ vss, vs.length = fs.length
  | [], out, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; exact ⟨[], by simp⟩
  | cur :: l, out, h => by
      obtain ⟨x, out', hx, hout', rfl⟩ := mapM_cons_eq_some.1 h
      simp only [windowRow, Option.map_eq_some_iff] at hx
      obtain ⟨vs, hvs, rfl⟩ := hx
      obtain ⟨vss, rfl, hlen, hall⟩ := mapM_windowRow hout'
      refine ⟨vs :: vss, rfl, by simp [hlen], fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact mapM_length hvs
      · exact hall v hv

/-- **A window relation keeps its input.** The output has one record per
input record, in input order: the input record followed by one value per
window function. -/
theorem windowRows_input {fs : List WindowRelFunction} {parts : List Expr}
    {sorts : List SortField} {rows out : List Row} (h : windowRows fs parts sorts rows = some out) :
    ∃ vss : List Row, out = List.zipWith (· ++ ·) rows vss ∧ vss.length = rows.length ∧
      ∀ vs ∈ vss, vs.length = fs.length := by
  simp only [windowRows, Option.bind_eq_some_iff] at h
  obtain ⟨es, hes, h⟩ := h
  obtain ⟨vss, rfl, hlen, hall⟩ := mapM_windowRow h
  rw [windowEntries_rows hes] at *
  exact ⟨vss, rfl, by simpa [← windowEntries_rows hes] using hlen, hall⟩

/-! ## Partitions -/

theorem mem_partitionOf {ds : List SortDirection} {es : List WindowEntry} {cur e : WindowEntry} :
    e ∈ partitionOf ds es cur ↔ e ∈ es ∧ e.pkey = cur.pkey := by
  simp [partitionOf, (insertionSort_perm _ _).mem_iff]

/-- The partition is ordered by the sort fields. -/
theorem partitionOf_sorted (ds : List SortDirection) (es : List WindowEntry) (cur : WindowEntry) :
    Sorted (fun a b : WindowEntry => lexLe ds a.okey b.okey) (partitionOf ds es cur) :=
  sorted_insertionSort (fun a b => lexLe_total ds a.okey b.okey) _

/-- Records with equal partition keys share one partition. -/
theorem partitionOf_congr {ds : List SortDirection} {es : List WindowEntry} {cur cur' : WindowEntry}
    (h : cur.pkey = cur'.pkey) : partitionOf ds es cur = partitionOf ds es cur' := by
  simp [partitionOf, h]

/-! ## Frames -/

/-- A frame is a sub-sequence of the ordered partition. -/
theorem frameFrom_sublist (ds : List SortDirection) (lo hi : Edge) :
    ∀ (j : Nat) (l : List WindowEntry), (frameFrom ds lo hi j l).Sublist l
  | _, [] => by simp [frameFrom]
  | j, e :: es => by
      simp only [frameFrom]
      split
      · exact (frameFrom_sublist ds lo hi (j + 1) es).cons_cons e
      · exact (frameFrom_sublist ds lo hi (j + 1) es).cons e

/-- **A frame never crosses a partition boundary.** -/
theorem frame_within_partition {ds : List SortDirection} {es : List WindowEntry}
    {cur e : WindowEntry} {lo hi : Edge} (h : e ∈ frame ds (partitionOf ds es cur) lo hi) :
    e ∈ es ∧ e.pkey = cur.pkey :=
  mem_partitionOf.1 ((frameFrom_sublist ds lo hi 0 _).subset h)

/-- `Unbounded` to `Unbounded` is the whole partition, in either mode. -/
theorem frame_unbounded (ds : List SortDirection) (l : List WindowEntry) :
    frame ds l .unbounded .unbounded = l := by
  suffices ∀ j, frameFrom ds .unbounded .unbounded j l = l from this 0
  induction l with
  | nil => simp [frameFrom]
  | cons e es ih => intro j; simp [frameFrom, Edge.lowerOk, Edge.upperOk, ih]

/-! ### `ROWS` -/

theorem frameFrom_rows (ds : List SortDirection) (lo hi : Int) : ∀ (j : Nat) (l : List WindowEntry),
    frameFrom ds (.row lo) (.row hi) j l = (l.take (hi + 1 - j).toNat).drop (lo - j).toNat
  | _, [] => by simp [frameFrom]
  | j, e :: es => by
      simp only [frameFrom, Edge.lowerOk, Edge.upperOk, frameFrom_rows ds lo hi (j + 1) es]
      by_cases h₂ : (j : Int) ≤ hi
      · have ht : (hi + 1 - j).toNat = (hi + 1 - ((j + 1 : Nat) : Int)).toNat + 1 := by omega
        rw [ht, List.take_succ_cons]
        by_cases h₁ : lo ≤ j
        · have hd : (lo - j).toNat = 0 := by omega
          have hd' : (lo - ((j : Int) + 1)).toNat = 0 := by omega
          simp [h₁, h₂, hd, hd']
        · have hd : (lo - j).toNat = (lo - ((j + 1 : Nat) : Int)).toNat + 1 := by omega
          simp [h₁, hd]
      · have ht : (hi + 1 - j).toNat = 0 := by omega
        have ht' : (hi + 1 - ((j : Int) + 1)).toNat = 0 := by omega
        simp [h₂, ht, ht']

/-- **`ROWS` frames are row-position slices** of the ordered partition: from
position `lo` through `hi`, intersected with the partition. Positions are not
clamped, so a frame may be empty and need not contain the current record. -/
theorem rows_frame_eq_slice (ds : List SortDirection) (l : List WindowEntry) (lo hi : Int) :
    frame ds l (.row lo) (.row hi) = (l.take (hi + 1).toNat).drop lo.toNat := by
  simpa [frame] using frameFrom_rows ds lo hi 0 l

/-- If the lower bound is after the upper bound, the frame is empty. -/
theorem rows_frame_empty (ds : List SortDirection) (l : List WindowEntry) {lo hi : Int}
    (h : hi < lo) : frame ds l (.row lo) (.row hi) = [] := by
  rw [rows_frame_eq_slice]
  apply List.drop_eq_nil_of_le
  simp only [List.length_take]
  omega

/-- A frame that starts past the last record is empty (e.g. `Following(1)`
through `Following(2)` at the last record). -/
theorem rows_frame_past_end (ds : List SortDirection) (l : List WindowEntry) {lo hi : Int}
    (h : l.length ≤ lo) : frame ds l (.row lo) (.row hi) = [] := by
  rw [rows_frame_eq_slice]
  apply List.drop_eq_nil_of_le
  simp only [List.length_take]
  omega

theorem rows_frame_single (ds : List SortDirection) {l : List WindowEntry} {pos : Nat}
    (h : pos < l.length) : frame ds l (.row pos) (.row pos) = [l[pos]] := by
  have h₁ : ((pos : Int) + 1).toNat = pos + 1 := by omega
  have h₂ : (pos : Int).toNat = pos := by omega
  rw [rows_frame_eq_slice, h₁, h₂, List.drop_take, Nat.add_sub_cancel_left,
    List.drop_eq_getElem_cons h]
  simp only [List.take_succ_cons, List.take_zero]

/-- **`ROWS` `CurrentRow` is the current record only**, even when it has peers. -/
theorem rows_currentRow_frame {parts : List Expr} {sorts : List SortField} {rows : List Row}
    {es : List WindowEntry} (hes : windowEntries parts sorts 0 rows = some es)
    (ds : List SortDirection) {cur : WindowEntry} (hcur : cur ∈ es) :
    let part := partitionOf ds es cur
    frame ds part (.row (part.findIdx (·.idx == cur.idx))) (.row (part.findIdx (·.idx == cur.idx)))
      = [cur] := by
  intro part
  have hlt : part.findIdx (·.idx == cur.idx) < part.length :=
    List.findIdx_lt_length_of_exists ⟨cur, mem_partitionOf.2 ⟨hcur, rfl⟩, by simp⟩
  rw [rows_frame_single ds hlt]
  have hp := List.findIdx_getElem (w := hlt)
  have hmem := (mem_partitionOf.1 (List.getElem_mem hlt)).1
  simp only [beq_iff_eq] at hp
  rw [windowEntries_idx_inj hes _ hmem cur hcur hp]

/-! ### `RANGE` -/

/-- A `RANGE` edge (not a row position). -/
def Edge.isKey : Edge → Bool
  | .row _ => false
  | _ => true

theorem lowerOk_key {ds : List SortDirection} {lo : Edge} (h : lo.isKey = true) (j : Nat)
    (e : WindowEntry) : lo.lowerOk ds j e = lo.lowerOk ds 0 e := by
  cases lo <;> simp_all [Edge.isKey, Edge.lowerOk]

theorem upperOk_key {ds : List SortDirection} {hi : Edge} (h : hi.isKey = true) (j : Nat)
    (e : WindowEntry) : hi.upperOk ds j e = hi.upperOk ds 0 e := by
  cases hi <;> simp_all [Edge.isKey, Edge.upperOk]

/-- A `RANGE` frame selects records by their ordering key alone. -/
theorem frame_keys (ds : List SortDirection) {lo hi : Edge} (hlo : lo.isKey = true)
    (hhi : hi.isKey = true) (l : List WindowEntry) :
    frame ds l lo hi = l.filter fun e => lo.lowerOk ds 0 e && hi.upperOk ds 0 e := by
  suffices ∀ j, frameFrom ds lo hi j l = l.filter fun e => lo.lowerOk ds 0 e && hi.upperOk ds 0 e
    from this 0
  induction l with
  | nil => simp [frameFrom]
  | cons e es ih =>
      intro j
      simp only [frameFrom, List.filter_cons, lowerOk_key hlo j e, upperOk_key hhi j e, ih]

/-- **`RANGE` frames are closed under peers**: a record whose ordering key
equals that of a framed record is framed too. -/
theorem range_frame_peer (ds : List SortDirection) {lo hi : Edge} (hlo : lo.isKey = true)
    (hhi : hi.isKey = true) {l : List WindowEntry} {e e' : WindowEntry}
    (he : e ∈ frame ds l lo hi) (he' : e' ∈ l) (hpeer : e'.okey = e.okey) :
    e' ∈ frame ds l lo hi := by
  rw [frame_keys ds hlo hhi] at he ⊢
  have hok : lo.lowerOk ds 0 e' = lo.lowerOk ds 0 e ∧ hi.upperOk ds 0 e' = hi.upperOk ds 0 e := by
    cases lo <;> cases hi <;> simp [Edge.lowerOk, Edge.upperOk, hpeer]
  simp only [List.mem_filter] at he ⊢
  exact ⟨he', by rw [hok.1, hok.2]; exact he.2⟩

/-- **`RANGE` frames do not depend on the order of peers**: any reordering of
the partition frames the same multiset of records. -/
theorem range_frame_perm (ds : List SortDirection) {lo hi : Edge} (hlo : lo.isKey = true)
    (hhi : hi.isKey = true) {l l' : List WindowEntry} (h : l.Perm l') :
    (frame ds l lo hi).Perm (frame ds l' lo hi) := by
  rw [frame_keys ds hlo hhi, frame_keys ds hlo hhi]
  exact h.filter _

/-! ### Peer groups -/

/-- Values of primitive types: the only values sort keys can hold. -/
def Value.isScalar : Value → Bool
  | .null | .bool _ | .int _ | .str _ => true
  | _ => false

theorem keyLe_refl (d : SortDirection) (a : Value) : keyLe d a a = true := by
  cases a <;> cases d <;>
    simp [keyLe, valueLe, SortDirection.ascending, Std.le_refl]

theorem lexLe_refl : ∀ (ds : List SortDirection) (a : List Value), lexLe ds a a = true
  | d :: ds, x :: xs => by simp [lexLe, keyLe_refl, lexLe_refl ds xs]
  | [], _ | _ :: _, [] => by simp [lexLe]

theorem keyLe_antisymm {d : SortDirection} {a b : Value} (ha : a.isScalar = true)
    (hb : b.isScalar = true) (h₁ : keyLe d a b = true) (h₂ : keyLe d b a = true) : a = b := by
  cases a <;> cases b <;> cases d <;>
    simp_all [Value.isScalar, keyLe, valueLe, Value.kind, SortDirection.ascending,
      SortDirection.nullsFirst]
  all_goals first
    | omega
    | exact Std.le_antisymm h₁ h₂
    | exact Std.le_antisymm h₂ h₁
    | (rename_i x y; cases x <;> cases y <;> simp_all)

/-- Ordering keys are peers exactly when they are equal. -/
theorem lexLe_antisymm : ∀ {ds : List SortDirection} {a b : List Value},
    a.length = ds.length → b.length = ds.length → (∀ v ∈ a, v.isScalar = true) →
      (∀ v ∈ b, v.isScalar = true) → lexLe ds a b = true → lexLe ds b a = true → a = b
  | [], [], [], _, _, _, _, _, _ => rfl
  | d :: ds, x :: xs, y :: ys, hla, hlb, hsa, hsb, h₁, h₂ => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hla hlb
      simp only [lexLe] at h₁ h₂
      have hx := hsa x (by simp)
      have hy := hsb y (by simp)
      by_cases hxy : keyLe d x y = true <;> by_cases hyx : keyLe d y x = true <;>
        simp only [hxy, hyx, Bool.and_self, Bool.and_true, ite_true, Bool.and_false,
          Bool.false_eq_true, ite_false] at h₁ h₂
      all_goals first
        | exact absurd h₂ hyx
        | exact absurd h₁ hxy
        | rw [keyLe_antisymm hx hy hxy hyx, lexLe_antisymm hla hlb (fun v hv => hsa v (by simp [hv]))
            (fun v hv => hsb v (by simp [hv])) h₁ h₂]
  | [], _ :: _, _, h, _, _, _, _, _ => by simp at h
  | [], [], _ :: _, _, h, _, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _, _, _, _ => by simp at h

/-- Well-formed ordering keys: one scalar value per sort field. -/
def KeysOk (ds : List SortDirection) (k : List Value) : Prop :=
  k.length = ds.length ∧ ∀ v ∈ k, v.isScalar = true

/-- **`RANGE` `CurrentRow` to `CurrentRow` is the peer group** of the current
record: the records of its partition with an equal ordering key. -/
theorem range_currentRow_frame {ds : List SortDirection} {l : List WindowEntry} {k : List Value}
    (hk : KeysOk ds k) (hl : ∀ e ∈ l, KeysOk ds e.okey) :
    frame ds l (.key k) (.key k) = l.filter fun e => decide (e.okey = k) := by
  rw [frame_keys ds rfl rfl]
  apply List.filter_congr
  intro e he
  simp only [Edge.lowerOk, Edge.upperOk]
  by_cases h : e.okey = k
  · simp [h, lexLe_refl]
  · have := fun h₁ h₂ => h (lexLe_antisymm (hl e he).1 hk.1 (hl e he).2 hk.2 h₁ h₂)
    simp only [h, decide_false, Bool.and_eq_false_iff]
    by_cases h₁ : lexLe ds k e.okey = true
    · exact .inr (by simpa using fun h₂ => this h₂ h₁)
    · exact .inl (by simpa using h₁)

theorem check_prim_scalar {v : Value} {p : Prim} {n : Bool} (h : Value.check v (.prim p n) = true) :
    v.isScalar = true := by
  cases v <;> simp_all [Value.check, Value.isScalar, Prim.admits]

/-- In a valid plan every ordering key is well formed. -/
theorem windowEntries_keysOk {s : Schema} {parts : List Expr} {sorts : List SortField}
    {rows : List Row} {es : List WindowEntry} (hrows : ∀ r ∈ rows, Value.checkRow r s = true)
    (hsorts : sorts.all (sortable s) = true) (hes : windowEntries parts sorts 0 rows = some es) :
    ∀ e ∈ es, KeysOk (sorts.map (·.direction)) e.okey := by
  intro e he
  have hrow : e.row ∈ rows := windowEntries_rows hes ▸ List.mem_map_of_mem he
  have hk := (windowEntries_keys hes e he).2
  refine ⟨by simp [mapM_length hk], fun v hv => ?_⟩
  obtain ⟨f, hf, hfv⟩ := mapM_mem hk v hv
  have hsort : sortable s f = true := List.all_eq_true.1 hsorts f hf
  simp only [sortable] at hsort
  split at hsort
  · rename_i p n hty
    obtain ⟨v', hv', hc⟩ := Expr.eval_sound (hrows _ hrow) hty
    rw [hfv] at hv'
    cases hv'
    exact check_prim_scalar hc
  · cases hsort

/-! ### `RANGE` offsets -/

theorem lexLe_single (d : SortDirection) (a b : Value) : lexLe [d] [a] [b] = keyLe d a b := by
  simp only [lexLe]
  split <;> simp_all

/-- **`RANGE` offsets select an interval of ordering values.** For current
value `v`, `Preceding(a)` through `Following(b)` frames the non-null values in
`[v - a, v + b]` when ascending and `[v - b, v + a]` when descending: preceding
always means earlier in the declared ordering. -/
theorem range_offset_interval {d : SortDirection} {pos j : Nat} {cur e : WindowEntry}
    {v x a b : Int} {ea eb : Expr} {lo hi : Edge} (hv : cur.okey = [.int v])
    (hx : e.okey = [.int x]) (ha : evalOffset cur.row ea = some a)
    (hb : evalOffset cur.row eb = some b)
    (hlo : (Bound.preceding ea).edge .range [d] pos cur = some lo)
    (hhi : (Bound.following eb).edge .range [d] pos cur = some hi) :
    (lo.lowerOk [d] j e && hi.upperOk [d] j e) =
      if d.ascending then decide (v - a ≤ x ∧ x ≤ v + b) else decide (v - b ≤ x ∧ x ≤ v + a) := by
  simp only [Bound.edge, offsetEdge, hv, ha, hb, Option.map_some, Option.some.injEq] at hlo hhi
  subst hlo hhi
  simp only [Edge.lowerOk, Edge.upperOk, hx, lexLe_single]
  cases d <;> simp [keyLe, valueLe, SortDirection.ascending, Bool.and_comm]

/-- An offset frame around a non-null current value excludes `null` ordering
values, wherever the nulls sort. -/
theorem range_offset_excludes_null {ds : List SortDirection} {d : SortDirection} {j : Nat}
    {e : WindowEntry} {b b' : Int} (hds : ds = [d]) (hx : e.okey = [.null]) :
    ((Edge.key [.int b]).lowerOk ds j e && (Edge.key [.int b']).upperOk ds j e) = false := by
  subst hds
  simp only [Edge.lowerOk, Edge.upperOk, hx, lexLe_single]
  cases d <;> simp [keyLe, SortDirection.nullsFirst]

/-- With a `null` current ordering value, an offset bound is `CurrentRow`
(the offset is not evaluated, so a `null` or negative offset is no error). -/
theorem range_null_current {d : SortDirection} {pos : Nat} {cur : WindowEntry} (e : Expr)
    (hv : cur.okey = [.null]) :
    (Bound.preceding e).edge .range [d] pos cur = Bound.currentRow.edge .range [d] pos cur ∧
      (Bound.following e).edge .range [d] pos cur = Bound.currentRow.edge .range [d] pos cur := by
  simp [Bound.edge, offsetEdge, hv]

/-! ### Zero offsets -/

/-- **A zero `ROWS` offset is `CurrentRow`.** -/
theorem rows_zero_offset {ds : List SortDirection} {pos : Nat} {cur : WindowEntry} {e : Expr}
    (h : evalOffset cur.row e = some 0) :
    (Bound.preceding e).edge .rows ds pos cur = Bound.currentRow.edge .rows ds pos cur ∧
      (Bound.following e).edge .rows ds pos cur = Bound.currentRow.edge .rows ds pos cur := by
  simp [Bound.edge, offsetEdge, h]

/-- **A zero `RANGE` offset is `CurrentRow`.** -/
theorem range_zero_offset {d : SortDirection} {pos : Nat} {cur : WindowEntry} {e : Expr} {v : Int}
    (hv : cur.okey = [.int v]) (h : evalOffset cur.row e = some 0) :
    (Bound.preceding e).edge .range [d] pos cur = Bound.currentRow.edge .range [d] pos cur ∧
      (Bound.following e).edge .range [d] pos cur = Bound.currentRow.edge .range [d] pos cur := by
  simp [Bound.edge, offsetEdge, hv, h]

/-! ## Ranking -/

/-- **Peers share their `rank` and `dense_rank`**, whatever their positions. -/
theorem rank_peer {ds : List SortDirection} {es : List WindowEntry} {cur cur' : WindowEntry}
    {f : WindowRelFunction} (hf : f.fn = .rank ∨ f.fn = .denseRank) (hp : cur.pkey = cur'.pkey)
    (ho : cur.okey = cur'.okey) (pos pos' : Nat) :
    f.eval ds (partitionOf ds es cur) pos cur = f.eval ds (partitionOf ds es cur') pos' cur' := by
  have hb : sortsBefore ds cur = sortsBefore ds cur' := by funext e; simp [sortsBefore, ho]
  rcases hf with hf | hf <;> simp [WindowRelFunction.eval, hf, hb, partitionOf_congr hp]

theorem dedupFrom_length_le {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (seen l : List α), (dedupFrom seen l).length ≤ l.length
  | _, [] => by simp [dedupFrom]
  | seen, x :: xs => by
      simp only [dedupFrom]
      split
      · have := dedupFrom_length_le seen xs; simp; omega
      · simpa using dedupFrom_length_le (x :: seen) xs

/-- **`dense_rank ≤ rank`.** -/
theorem denseRank_le_rank {ds : List SortDirection} {part : List WindowEntry} {pos : Nat}
    {cur : WindowEntry} {lo hi : Bound} {bt : BoundsType} {r d : Value}
    (hr : WindowRelFunction.eval ds part pos cur ⟨.rank, bt, lo, hi⟩ = some r)
    (hd : WindowRelFunction.eval ds part pos cur ⟨.denseRank, bt, lo, hi⟩ = some d) :
    ∃ i k : Int, r = .int i ∧ d = .int k ∧ k ≤ i := by
  simp only [WindowRelFunction.eval, countValue] at hr hd
  split at hr <;> split at hd <;> simp only [Option.some.injEq, reduceCtorEq] at hr hd
  subst hr hd
  refine ⟨_, _, rfl, rfl, ?_⟩
  have := dedupFrom_length_le [] ((part.filter (sortsBefore ds cur)).map (·.okey))
  simp only [List.length_map] at this
  simp only [dedup]
  omega

end Substrait
