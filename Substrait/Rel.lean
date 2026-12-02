-- SPDX-License-Identifier: Apache-2.0
import Substrait.Expr
import Substrait.Bag

/-!
# Relations

A model of the logical relations of `site/docs/relations/logical_relations.md`:
`ReadRel` (virtual table), `FilterRel`, `ProjectRel`, `CrossRel`, `JoinRel`,
`SetRel`, `FetchRel`, `SortRel`, and `AggregateRel`, plus `RelCommon.emit`,
and the physical `ConsistentPartitionWindowRel`, which carries the window
function semantics of `site/docs/expressions/window_functions.md`.

* `Rel.schema` derives the output schema, returning `none` for invalid plans.
* `Rel.eval` executes a plan, returning `none` on a runtime error
  (e.g. a `LEFT_SINGLE` join with more than one match).

The result of a relation is a list of records. Only `SortRel` (and `FetchRel`
below it) gives meaning to the order; every other relation is specified up to
multiset equality. The window relation sorts each partition stably, so its
`ROWS` frames break ties between peers by input order.
-/

namespace Substrait

/-! ## Emit -/

/-- `RelCommon.emit_kind`: `none` is `Direct`, `some m` is `Emit.output_mapping`. -/
abbrev Emit := Option (List Nat)

/-- Remap a direct output (a schema or a record) through an emit. -/
def applyEmit {α : Type} : Emit → List α → Option (List α)
  | none, xs => some xs
  | some m, xs => m.mapM (xs[·]?)

def emitRows (e : Emit) (rows : List Row) : Option (List Row) := rows.mapM (applyEmit e)

/-! ## Relation syntax -/

inductive JoinType where
  | inner | outer | left | right
  | leftSemi | rightSemi | leftAnti | rightAnti
  | leftSingle | rightSingle | leftMark | rightMark
  deriving DecidableEq, Repr

inductive SetOp where
  | minusPrimary | minusPrimaryAll | minusMultiset
  | intersectionPrimary | intersectionMultiset | intersectionMultisetAll
  | unionDistinct | unionAll
  deriving DecidableEq, Repr

inductive SortDirection where
  | ascNullsFirst | ascNullsLast | descNullsFirst | descNullsLast
  deriving DecidableEq, Repr

structure SortField where
  expr : Expr
  direction : SortDirection

/-- Aggregate measures. -/
inductive Measure where
  | countStar
  /-- Number of non-null values. -/
  | count (arg : Expr)
  /-- `sum` over `i8`..`i64` with `overflow: ERROR`; `null` when there is no
  non-null input. -/
  | sum (arg : Expr)
  | min (arg : Expr)
  | max (arg : Expr)

/-- `Expression.WindowFunction.BoundsType`. -/
inductive BoundsType where
  | unspecified | rows | range
  deriving DecidableEq, Repr

/-- `Expression.WindowFunction.Bound`. An offset is the bound's `offset_expr`;
the deprecated integer `offset` field is not modeled. -/
inductive Bound where
  | unbounded
  | currentRow
  | preceding (offset : Expr)
  | following (offset : Expr)

/-- Window functions: the ranking functions of `functions_arithmetic.yaml`,
which see the whole partition, and functions evaluated over the frame. -/
inductive WindowFn where
  | rowNumber
  | rank
  | denseRank
  /-- An aggregate function applied to the records of the frame. -/
  | aggregate (m : Measure)
  | firstValue (arg : Expr)
  | lastValue (arg : Expr)

/-- `ConsistentPartitionWindowRel.WindowRelFunction`. Unset bounds are `Unbounded`. -/
structure WindowRelFunction where
  fn : WindowFn
  boundsType : BoundsType
  lowerBound : Bound := .unbounded
  upperBound : Bound := .unbounded

inductive Rel where
  /-- `ReadRel` over a `VirtualTable`, with its optional (mandatory-to-apply)
  `filter`, interpreted against the base schema. -/
  | read (baseSchema : Schema) (filter : Option Expr) (values : List Row) (emit : Emit := none)
  | filter (input : Rel) (condition : Expr) (emit : Emit := none)
  | project (input : Rel) (expressions : List Expr) (emit : Emit := none)
  | cross (left right : Rel) (emit : Emit := none)
  | join (left right : Rel) (expression : Expr) (postJoinFilter : Option Expr)
      (type : JoinType) (emit : Emit := none)
  | set (op : SetOp) (primary : Rel) (secondaries : List Rel) (emit : Emit := none)
  /-- `FetchRel`: `count = none` returns all remaining records. -/
  | fetch (input : Rel) (offset : Nat) (count : Option Nat) (emit : Emit := none)
  | sort (input : Rel) (sorts : List SortField) (emit : Emit := none)
  | aggregate (input : Rel) (groupingExpressions : List Expr)
      (groupingSets : List (List Nat)) (measures : List Measure) (emit : Emit := none)
  /-- `ConsistentPartitionWindowRel`: each input record followed by one value
  per window function. -/
  | window (input : Rel) (functions : List WindowRelFunction) (partitions : List Expr)
      (sorts : List SortField) (emit : Emit := none)

/-! ## Schema derivation helpers -/

/-- A boolean condition that is optional (absent means `true`). -/
def optPredicate (s : Schema) : Option Expr → Bool
  | none => true
  | some c => c.isPredicate s

def JoinType.outputSchema : JoinType → Schema → Schema → Schema
  | .inner, l, r => l ++ r
  | .outer, l, r => Schema.nullable l ++ Schema.nullable r
  | .left, l, r => l ++ Schema.nullable r
  | .right, l, r => Schema.nullable l ++ r
  | .leftSemi, l, _ | .leftAnti, l, _ => l
  | .rightSemi, _, r | .rightAnti, _, r => r
  | .leftSingle, l, r => l ++ Schema.nullable r
  | .rightSingle, l, r => Schema.nullable l ++ r
  | .leftMark, l, _ => l ++ [boolTy true]
  | .rightMark, _, r => r ++ [boolTy true]

/-- Field-wise compatibility: identical types up to outermost nullability. -/
def compatible : Schema → Schema → Bool
  | [], [] => true
  | a :: as, b :: bs => a.sameKind b && compatible as bs
  | _, _ => false

/-- Field-wise: nullable in at least one schema. -/
def anyNulls (n : Nat) : List Schema → List Bool
  | [] => List.replicate n false
  | s :: ss => List.zipWith (· || ·) (Schema.nulls s) (anyNulls n ss)

/-- Field-wise: nullable in every schema. -/
def allNulls (n : Nat) : List Schema → List Bool
  | [] => List.replicate n true
  | s :: ss => List.zipWith (· && ·) (Schema.nulls s) (allNulls n ss)

/-- Output nullability of a set operation ("Output Nullability" column). -/
def SetOp.outputNulls (op : SetOp) (p : Schema) (ss : List Schema) : List Bool :=
  match op with
  | .minusPrimary | .minusPrimaryAll | .minusMultiset => Schema.nulls p
  | .intersectionPrimary => List.zipWith (· && ·) (Schema.nulls p) (anyNulls p.length ss)
  | .intersectionMultiset | .intersectionMultisetAll =>
      List.zipWith (· && ·) (Schema.nulls p) (allNulls p.length ss)
  | .unionDistinct | .unionAll => List.zipWith (· || ·) (Schema.nulls p) (anyNulls p.length ss)

def SetOp.outputSchema (op : SetOp) (p : Schema) (ss : List Schema) : Schema :=
  List.zipWith Ty.withNullable p (op.outputNulls p ss)

def Measure.typeOf (s : Schema) : Measure → Option Ty
  | .countStar => some (.prim .i64 false)
  | .count e => (e.typeOf s).map fun _ => .prim .i64 false
  | .sum e =>
      match e.typeOf s with
      | some (.prim p _) => if p.isInt then some (.prim .i64 true) else none
      | _ => none
  | .min e | .max e =>
      match e.typeOf s with
      | some (.prim p _) => some (.prim p true)
      | _ => none

/-- No grouping sets behaves as a single empty grouping set. -/
def normalizeSets : List (List Nat) → List (List Nat)
  | [] => [[]]
  | s :: ss => s :: ss

/-- `flags[j]`: grouping expression `j` is part of grouping set `gs`. -/
def setFlags (n : Nat) (gs : List Nat) : List Bool := (List.range n).map fun j => decide (j ∈ gs)

/-- `flags[j]`: grouping expression `j` is part of every grouping set. -/
def everyFlags (n : Nat) (sets : List (List Nat)) : List Bool :=
  (List.range n).map fun j => sets.all fun gs => decide (j ∈ gs)

/-- Grouping columns that do not appear in all grouping sets become nullable. -/
def groupingSchema (flags : List Bool) (tys : Schema) : Schema :=
  List.zipWith (fun f t => if f then t else t.withNullable true) flags tys

/-- Grouping columns, then measures, then the grouping-set index if there is
more than one grouping set. -/
def aggregateOutput (n : Nat) (sets : List (List Nat)) (gtys mtys : Schema) : Schema :=
  groupingSchema (everyFlags n sets) gtys ++ mtys ++
    (if 1 < sets.length then [.prim .i32 false] else [])

/-- Grouping-set references are in range, every grouping expression is used by
some grouping set, the set index fits an `i32`, and the output has a column. -/
def aggregateValid (n : Nat) (sets : List (List Nat)) (out : Schema) : Bool :=
  sets.all (·.all (· < n)) && (List.range n).all (fun j => sets.any fun gs => decide (j ∈ gs))
    && decide (sets.length ≤ i32Max) && !out.isEmpty

def aggregateSchema (s : Schema) (gexprs : List Expr) (sets : List (List Nat))
    (measures : List Measure) : Option Schema :=
  match gexprs.mapM (Expr.typeOf s), measures.mapM (Measure.typeOf s) with
  | some gtys, some mtys =>
      let out := aggregateOutput gexprs.length (normalizeSets sets) gtys mtys
      if aggregateValid gexprs.length (normalizeSets sets) out then some out else none
  | _, _ => none

def sortable (s : Schema) (f : SortField) : Bool :=
  match f.expr.typeOf s with
  | some (.prim ..) => true
  | _ => false

/-! ### Window schema -/

/-- A literal zero, which must be written as `CurrentRow` instead. -/
def Expr.isZeroLit : Expr → Bool
  | .lit (.int 0) _ => true
  | _ => false

/-- A `Preceding` / `Following` offset expression is valid. `ROWS` needs an
`i64` offset. `RANGE` needs exactly one ordering expression, of an integer type
`T`, and an offset of type `T`: among the modeled types these are the only
pairs with `add(T, D) -> T` and `subtract(T, D) -> T`. -/
def offsetValid (s : Schema) (sorts : List SortField) (bt : BoundsType) (e : Expr) : Bool :=
  !e.isZeroLit &&
    match bt, e.typeOf s, sorts with
    | .rows, some (.prim .i64 _), _ => true
    | .range, some (.prim q _), [f] =>
        match f.expr.typeOf s with
        | some (.prim p _) => p.isInt && decide (p = q)
        | _ => false
    | _, _, _ => false

def Bound.valid (s : Schema) (sorts : List SortField) (bt : BoundsType) : Bound → Bool
  | .preceding e | .following e => offsetValid s sorts bt e
  | .unbounded | .currentRow => true

/-- Result types, from the `return` of each function's `DECLARED_OUTPUT`
signature, except `first_value` / `last_value` (see `lean/README.md`). -/
def WindowFn.typeOf (s : Schema) : WindowFn → Option Ty
  | .rowNumber | .rank | .denseRank => some (.prim .i64 true)
  | .aggregate m => m.typeOf s
  | .firstValue e | .lastValue e => (e.typeOf s).map (·.withNullable true)

/-- `BOUNDS_TYPE_UNSPECIFIED` is rejected. -/
def WindowRelFunction.typeOf (s : Schema) (sorts : List SortField) (f : WindowRelFunction) :
    Option Ty :=
  if f.boundsType != .unspecified && f.lowerBound.valid s sorts f.boundsType &&
      f.upperBound.valid s sorts f.boundsType
  then f.fn.typeOf s else none

/-- The input fields followed by one field per window function. -/
def windowSchema (s : Schema) (fs : List WindowRelFunction) (parts : List Expr)
    (sorts : List SortField) : Option Schema :=
  if !fs.isEmpty && parts.all (fun e => (e.typeOf s).isSome) && sorts.all (sortable s) then
    (fs.mapM (WindowRelFunction.typeOf s sorts)).map (s ++ ·)
  else none

mutual
def Rel.schema : Rel → Option Schema
  | .read base flt values emit =>
      if Ty.wfList base && values.all (Value.checkRow · base) && optPredicate base flt
      then applyEmit emit base else none
  | .filter input c emit =>
      match input.schema with
      | some s => if c.isPredicate s then applyEmit emit s else none
      | none => none
  | .project input es emit =>
      match input.schema with
      | some s =>
          match es.mapM (Expr.typeOf s) with
          | some ts => if es.isEmpty then none else applyEmit emit (s ++ ts)
          | none => none
      | none => none
  | .cross l r emit =>
      match l.schema, r.schema with
      | some a, some b => applyEmit emit (a ++ b)
      | _, _ => none
  | .join l r c post t emit =>
      match l.schema, r.schema with
      | some a, some b =>
          if c.isPredicate (a ++ b) && optPredicate (t.outputSchema a b) post
          then applyEmit emit (t.outputSchema a b) else none
      | _, _ => none
  | .set op p ss emit =>
      match p.schema, Rel.schemas ss with
      | some sp, some sss =>
          if !sss.isEmpty && sss.all (compatible sp) then applyEmit emit (op.outputSchema sp sss)
          else none
      | _, _ => none
  | .fetch input _ _ emit =>
      match input.schema with
      | some s => applyEmit emit s
      | none => none
  | .sort input sorts emit =>
      match input.schema with
      | some s => if !sorts.isEmpty && sorts.all (sortable s) then applyEmit emit s else none
      | none => none
  | .aggregate input gexprs sets measures emit =>
      match input.schema with
      | some s => (aggregateSchema s gexprs sets measures).bind (applyEmit emit)
      | none => none
  | .window input fs parts sorts emit =>
      match input.schema with
      | some s => (windowSchema s fs parts sorts).bind (applyEmit emit)
      | none => none

def Rel.schemas : List Rel → Option (List Schema)
  | [] => some []
  | r :: rs =>
      match r.schema, Rel.schemas rs with
      | some s, some ss => some (s :: ss)
      | _, _ => none
end

/-! ## Evaluation helpers -/

def isTrue (v : Value) : Bool := v == .bool true

/-- Keep the records for which `c` is `true` (`false` and `null` drop the record). -/
def selectRows (c : Expr) (rows : List Row) : Option (List Row) :=
  (rows.mapM fun r => (c.eval r).map fun v => (r, v)).map fun ps =>
    (ps.filter fun p => isTrue p.2).map (·.1)

def optSelect : Option Expr → List Row → Option (List Row)
  | none, rows => some rows
  | some c, rows => selectRows c rows

def projectRows (es : List Expr) (rows : List Row) : Option (List Row) :=
  rows.mapM fun r => (es.mapM (Expr.eval r)).map (r ++ ·)

def crossRows (ls rs : List Row) : List Row := ls.flatMap fun l => rs.map (l ++ ·)

/-! ### Joins

A join probes each record of the *preserved* side against every record of the
other side. `mk o i` builds the combined record (`left ++ right`) from a probe
record `o` and a partner `i`. -/

abbrev Probe := List (Row × List (Row × Value))

def probe (c : Expr) (mk : Row → Row → Row) (outer inner : List Row) : Option Probe :=
  outer.mapM fun o => (inner.mapM fun i => (c.eval (mk o i)).map fun v => (i, v)).map fun ms => (o, ms)

/-- Join partners: the records for which the condition is `true`. -/
def hits (ms : List (Row × Value)) : List Row := (ms.filter fun m => isTrue m.2).map (·.1)

def matchedRows (mk : Row → Row → Row) (P : Probe) : List Row :=
  P.flatMap fun g => (hits g.2).map (mk g.1)

def preservedRows (mk : Row → Row → Row) (w : Nat) (P : Probe) : List Row :=
  P.flatMap fun g =>
    match hits g.2 with
    | [] => [mk g.1 (nullRow w)]
    | hs => hs.map (mk g.1)

def unmatchedRows (mk : Row → Row → Row) (w : Nat) (P : Probe) : List Row :=
  (P.filter fun g => (hits g.2).isEmpty).map fun g => mk g.1 (nullRow w)

def semiRows (P : Probe) : List Row := (P.filter fun g => !(hits g.2).isEmpty).map (·.1)

def antiRows (P : Probe) : List Row := (P.filter fun g => (hits g.2).isEmpty).map (·.1)

def singleRows (mk : Row → Row → Row) (w : Nat) (P : Probe) : Option (List Row) :=
  P.mapM fun g =>
    match hits g.2 with
    | [] => some (mk g.1 (nullRow w))
    | [i] => some (mk g.1 i)
    | _ => none

/-- Mark: `true` if some partner matches, else `null` if the condition was
`null` for some partner, else `false`. -/
def markValue (ms : List (Row × Value)) : Value :=
  if ms.any (fun m => isTrue m.2) then .bool true
  else if ms.any (fun m => m.2 == .null) then .null
  else .bool false

def markRows (P : Probe) : List Row := P.map fun g => g.1 ++ [markValue g.2]

/-- `left ++ right` from a left probe record. -/
def lr (l r : Row) : Row := l ++ r
/-- `left ++ right` from a right probe record. -/
def rl (r l : Row) : Row := l ++ r

/-- Direct output of a join; `wl`/`wr` are the left/right field counts. -/
def joinRows (t : JoinType) (c : Expr) (wl wr : Nat) (ls rs : List Row) : Option (List Row) :=
  match t with
  | .inner => (probe c lr ls rs).map (matchedRows lr)
  | .left => (probe c lr ls rs).map (preservedRows lr wr)
  | .right => (probe c rl rs ls).map (preservedRows rl wl)
  | .outer =>
      match probe c lr ls rs, probe c rl rs ls with
      | some pl, some pr => some (preservedRows lr wr pl ++ unmatchedRows rl wl pr)
      | _, _ => none
  | .leftSemi => (probe c lr ls rs).map semiRows
  | .rightSemi => (probe c rl rs ls).map semiRows
  | .leftAnti => (probe c lr ls rs).map antiRows
  | .rightAnti => (probe c rl rs ls).map antiRows
  | .leftSingle => (probe c lr ls rs).bind (singleRows lr wr)
  | .rightSingle => (probe c rl rs ls).bind (singleRows rl wl)
  | .leftMark => (probe c lr ls rs).map markRows
  | .rightMark => (probe c rl rs ls).map markRows

/-! ### Set operations -/

def setRows (op : SetOp) (p : List Row) (ss : List (List Row)) : List Row :=
  match op with
  | .minusPrimary => dedup (p.filter fun x => ss.all fun s => decide (x ∉ s))
  | .minusPrimaryAll => bagDiff p ss.flatten
  | .minusMultiset => p.filter fun x => !(ss.all fun s => decide (x ∈ s))
  | .intersectionPrimary => dedup (p.filter fun x => ss.any fun s => decide (x ∈ s))
  | .intersectionMultiset => dedup (p.filter fun x => ss.all fun s => decide (x ∈ s))
  | .intersectionMultisetAll => ss.foldl bagInter p
  | .unionDistinct => dedup (p ++ ss.flatten)
  | .unionAll => p ++ ss.flatten

/-! ### Fetch -/

def fetchRows (offset : Nat) (count : Option Nat) (rows : List Row) : List Row :=
  match count with
  | none => rows.drop offset
  | some c => (rows.drop offset).take c

/-! ### Sort -/

def SortDirection.ascending : SortDirection → Bool
  | .ascNullsFirst | .ascNullsLast => true
  | _ => false

def SortDirection.nullsFirst : SortDirection → Bool
  | .ascNullsFirst | .descNullsFirst => true
  | _ => false

/-- Orders values of different kinds, which only meet in ill-typed plans. -/
def Value.kind : Value → Nat
  | .null => 0
  | .bool _ => 1
  | .int _ => 2
  | .str _ => 3
  | .struct _ => 4
  | .list _ => 5

/-- The natural order of a non-null value of a primitive type. -/
def valueLe : Value → Value → Bool
  | .bool a, .bool b => !a || b
  | .int a, .int b => decide (a ≤ b)
  | .str a, .str b => decide (a ≤ b)
  | a, b => decide (a.kind ≤ b.kind)

def keyLe (d : SortDirection) : Value → Value → Bool
  | .null, .null => true
  | .null, _ => d.nullsFirst
  | _, .null => !d.nullsFirst
  | a, b => if d.ascending then valueLe a b else valueLe b a

/-- Lexicographic order over the sort keys: later keys only break ties. -/
def lexLe : List SortDirection → List Value → List Value → Bool
  | d :: ds, a :: as, b :: bs =>
      if keyLe d a b && keyLe d b a then lexLe ds as bs else keyLe d a b
  | _, _, _ => true

def insertSorted {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertSorted le x ys

/-- Stable insertion sort. -/
def insertionSort {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertSorted le x (insertionSort le xs)

def sortKeys (sorts : List SortField) (rows : List Row) : Option (List (List Value × Row)) :=
  rows.mapM fun r => (sorts.mapM fun f : SortField => f.expr.eval r).map fun k => (k, r)

def sortRows (sorts : List SortField) (rows : List Row) : Option (List Row) :=
  (sortKeys sorts rows).map fun keyed =>
    (insertionSort (fun a b => lexLe (sorts.map (·.direction)) a.1 b.1) keyed).map (·.2)

/-! ### Aggregate -/

def countValue (n : Nat) : Option Value := if (n : Int) ≤ i64Max then some (.int n) else none

/-- The minimum (`isMin`) or maximum of a list of non-null values; `null` if empty. -/
def extreme (isMin : Bool) : List Value → Value
  | [] => .null
  | v :: vs => vs.foldl (fun acc x => if (if isMin then valueLe acc x else valueLe x acc) then acc else x) v

def nonNull (vs : List Value) : List Value := vs.filter (· != .null)

def Value.intOr0 : Value → Int
  | .int i => i
  | _ => 0

/-- `sum` with `overflow: ERROR`: a result outside `i64` is a runtime error. -/
def sumValue (vs : List Value) : Option Value :=
  if vs.isEmpty then some .null
  else
    let t := (vs.map Value.intOr0).sum
    if Int.inBits 64 t then some (.int t) else none

def Measure.eval (rows : List Row) : Measure → Option Value
  | .countStar => countValue rows.length
  | .count e => (rows.mapM e.eval).bind fun vs => countValue (nonNull vs).length
  | .sum e => (rows.mapM e.eval).bind fun vs => sumValue (nonNull vs)
  | .min e => (rows.mapM e.eval).map fun vs => extreme true (nonNull vs)
  | .max e => (rows.mapM e.eval).map fun vs => extreme false (nonNull vs)

/-- Grouping key of a record within a grouping set: values outside the set are null. -/
def maskKey (flags : List Bool) (vals : List Value) : List Value :=
  List.zipWith (fun f v => if f then v else .null) flags vals

abbrev Groups := List (List Value × List Row)

def insertGroup (k : List Value) (r : Row) : Groups → Groups
  | [] => [(k, [r])]
  | g :: gs => if g.1 = k then (g.1, r :: g.2) :: gs else g :: insertGroup k r gs

def groupBy : List (List Value × Row) → Groups
  | [] => []
  | e :: es => insertGroup e.1 e.2 (groupBy es)

/-- Output of one grouping set. `entries` pairs each input record with the
values of all grouping expressions. The empty grouping set folds all records
(even zero records) into one. -/
def aggregateSet (n : Nat) (measures : List Measure) (tag : Bool)
    (entries : List (List Value × Row)) (k : Nat) (gs : List Nat) : Option (List Row) :=
  let groups : Groups :=
    match gs with
    | [] => [(nullRow n, entries.map (·.2))]
    | _ :: _ => groupBy (entries.map fun e => (maskKey (setFlags n gs) e.1, e.2))
  groups.mapM fun g =>
    (measures.mapM (Measure.eval g.2)).map fun vs => g.1 ++ vs ++ (if tag then [.int k] else [])

def aggregateSets (n : Nat) (measures : List Measure) (tag : Bool)
    (entries : List (List Value × Row)) : Nat → List (List Nat) → Option (List Row)
  | _, [] => some []
  | k, gs :: rest =>
      match aggregateSet n measures tag entries k gs, aggregateSets n measures tag entries (k + 1) rest with
      | some a, some b => some (a ++ b)
      | _, _ => none

def aggregateRows (gexprs : List Expr) (sets : List (List Nat)) (measures : List Measure)
    (rows : List Row) : Option (List Row) :=
  (rows.mapM fun r => (gexprs.mapM (Expr.eval r)).map fun g => (g, r)).bind fun entries =>
    aggregateSets gexprs.length measures (decide (1 < (normalizeSets sets).length)) entries 0
      (normalizeSets sets)

/-! ### Window -/

/-- An input record with its input position, partition key, and ordering key. -/
structure WindowEntry where
  idx : Nat
  pkey : List Value
  okey : List Value
  row : Row

def windowEntries (parts : List Expr) (sorts : List SortField) :
    Nat → List Row → Option (List WindowEntry)
  | _, [] => some []
  | i, r :: rs =>
      match parts.mapM (Expr.eval r), sorts.mapM (fun f : SortField => f.expr.eval r),
        windowEntries parts sorts (i + 1) rs with
      | some p, some o, some es => some (⟨i, p, o, r⟩ :: es)
      | _, _, _ => none

/-- The partition of `cur` (equal partition keys; `null` equals `null`),
ordered by the sort fields. The sort is stable, so peers keep their input order. -/
def partitionOf (ds : List SortDirection) (es : List WindowEntry) (cur : WindowEntry) :
    List WindowEntry :=
  insertionSort (fun a b => lexLe ds a.okey b.okey) (es.filter fun e => decide (e.pkey = cur.pkey))

/-- One end of a frame, resolved for the current record. -/
inductive Edge where
  | unbounded
  /-- `ROWS`: a row position in the ordered partition, which may lie outside it. -/
  | row (pos : Int)
  /-- `RANGE`: an ordering key; the edge reaches every peer of the key. -/
  | key (k : List Value)

/-- The record `e` at position `j` is not before a lower edge. -/
def Edge.lowerOk (ds : List SortDirection) : Edge → Nat → WindowEntry → Bool
  | .unbounded, _, _ => true
  | .row p, j, _ => decide (p ≤ j)
  | .key k, _, e => lexLe ds k e.okey

/-- The record `e` at position `j` is not after an upper edge. -/
def Edge.upperOk (ds : List SortDirection) : Edge → Nat → WindowEntry → Bool
  | .unbounded, _, _ => true
  | .row p, j, _ => decide ((j : Int) ≤ p)
  | .key k, _, e => lexLe ds e.okey k

/-- An offset must evaluate to a non-negative integer; `null` or negative is a
runtime error. -/
def evalOffset (r : Row) (e : Expr) : Option Int :=
  match e.eval r with
  | some (.int n) => if 0 ≤ n then some n else none
  | _ => none

/-- The edge of `Preceding(e)` (`later = false`) or `Following(e)`
(`later = true`). `ROWS` counts positions without clamping. `RANGE` computes
the boundary value `v ± n` exactly, in the direction of the ordering; a `null`
current ordering value makes the bound `CurrentRow`. -/
def offsetEdge (bt : BoundsType) (ds : List SortDirection) (pos : Nat) (cur : WindowEntry)
    (later : Bool) (e : Expr) : Option Edge :=
  match bt, ds, cur.okey with
  | .rows, _, _ => (evalOffset cur.row e).map fun n => .row (if later then pos + n else pos - n)
  | .range, [_], [.null] => some (.key cur.okey)
  | .range, [d], [.int v] =>
      (evalOffset cur.row e).map fun n => .key [.int (if d.ascending == later then v + n else v - n)]
  | _, _, _ => none

/-- Resolve a bound for the current record at position `pos` of its partition. -/
def Bound.edge (bt : BoundsType) (ds : List SortDirection) (pos : Nat) (cur : WindowEntry) :
    Bound → Option Edge
  | .unbounded => some .unbounded
  | .currentRow =>
      match bt with
      | .rows => some (.row pos)
      | .range => some (.key cur.okey)
      | .unspecified => none
  | .preceding e => offsetEdge bt ds pos cur false e
  | .following e => offsetEdge bt ds pos cur true e

/-- The records at positions `j, j + 1, …` that lie between both edges, in order. -/
def frameFrom (ds : List SortDirection) (lo hi : Edge) : Nat → List WindowEntry → List WindowEntry
  | _, [] => []
  | j, e :: es =>
      if lo.lowerOk ds j e && hi.upperOk ds j e then e :: frameFrom ds lo hi (j + 1) es
      else frameFrom ds lo hi (j + 1) es

/-- The frame of an ordered partition between two edges. -/
def frame (ds : List SortDirection) (part : List WindowEntry) (lo hi : Edge) : List WindowEntry :=
  frameFrom ds lo hi 0 part

/-- The records of the frame of `f` for the current record. -/
def WindowRelFunction.frameRows (f : WindowRelFunction) (ds : List SortDirection)
    (part : List WindowEntry) (pos : Nat) (cur : WindowEntry) : Option (List Row) :=
  match f.lowerBound.edge f.boundsType ds pos cur, f.upperBound.edge f.boundsType ds pos cur with
  | some lo, some hi => some ((frame ds part lo hi).map (·.row))
  | _, _ => none

/-- `e` sorts strictly before `cur`: before it, and not a peer. -/
def sortsBefore (ds : List SortDirection) (cur e : WindowEntry) : Bool :=
  lexLe ds e.okey cur.okey && !lexLe ds cur.okey e.okey

/-- The value of a window function for the current record at position `pos`
of its ordered partition. Ranking functions ignore the frame. -/
def WindowRelFunction.eval (ds : List SortDirection) (part : List WindowEntry) (pos : Nat)
    (cur : WindowEntry) (f : WindowRelFunction) : Option Value :=
  match f.fn with
  | .rowNumber => countValue (pos + 1)
  | .rank => countValue ((part.filter (sortsBefore ds cur)).length + 1)
  | .denseRank => countValue ((dedup ((part.filter (sortsBefore ds cur)).map (·.okey))).length + 1)
  | .aggregate m => (f.frameRows ds part pos cur).bind m.eval
  | .firstValue e =>
      (f.frameRows ds part pos cur).bind fun
        | [] => some .null
        | r :: _ => e.eval r
  | .lastValue e =>
      (f.frameRows ds part pos cur).bind fun rows =>
        match rows.getLast? with
        | none => some .null
        | some r => e.eval r

/-- The output record for `cur`. All functions see the same partition order. -/
def windowRow (fs : List WindowRelFunction) (ds : List SortDirection) (es : List WindowEntry)
    (cur : WindowEntry) : Option Row :=
  let part := partitionOf ds es cur
  (fs.mapM (WindowRelFunction.eval ds part (part.findIdx (·.idx == cur.idx)) cur)).map (cur.row ++ ·)

/-- Output records are in input order. -/
def windowRows (fs : List WindowRelFunction) (parts : List Expr) (sorts : List SortField)
    (rows : List Row) : Option (List Row) :=
  (windowEntries parts sorts 0 rows).bind fun es =>
    es.mapM (windowRow fs (sorts.map (·.direction)) es)

/-! ## Evaluation -/

mutual
def Rel.eval : Rel → Option (List Row)
  | .read _ flt values emit => (optSelect flt values).bind (emitRows emit)
  | .filter input c emit => (input.eval.bind (selectRows c)).bind (emitRows emit)
  | .project input es emit => (input.eval.bind (projectRows es)).bind (emitRows emit)
  | .cross l r emit =>
      match l.eval, r.eval with
      | some ls, some rs => emitRows emit (crossRows ls rs)
      | _, _ => none
  | .join l r c post t emit =>
      match l.eval, r.eval, l.schema, r.schema with
      | some ls, some rs, some a, some b =>
          ((joinRows t c a.length b.length ls rs).bind (optSelect post)).bind (emitRows emit)
      | _, _, _, _ => none
  | .set op p ss emit =>
      match p.eval, Rel.evals ss with
      | some ps, some sss => emitRows emit (setRows op ps sss)
      | _, _ => none
  | .fetch input off cnt emit => input.eval.bind fun rows => emitRows emit (fetchRows off cnt rows)
  | .sort input sorts emit => (input.eval.bind (sortRows sorts)).bind (emitRows emit)
  | .aggregate input gexprs sets measures emit =>
      (input.eval.bind (aggregateRows gexprs sets measures)).bind (emitRows emit)
  | .window input fs parts sorts emit =>
      (input.eval.bind (windowRows fs parts sorts)).bind (emitRows emit)

def Rel.evals : List Rel → Option (List (List Row))
  | [] => some []
  | r :: rs =>
      match r.eval, Rel.evals rs with
      | some x, some xs => some (x :: xs)
      | _, _ => none
end

end Substrait
