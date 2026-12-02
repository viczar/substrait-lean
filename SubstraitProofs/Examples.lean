-- SPDX-License-Identifier: Apache-2.0
import Substrait

/-!
# Specification examples

Every example below is transcribed from the specification text and checked by
the Lean kernel (`decide`), so a change to the model that contradicts the
documented behaviour fails the build.
-/

namespace Substrait.Examples

open Substrait

/-! ## Helpers -/

def R : Ty := .prim .i64 false
def N : Ty := .prim .i64 true

/-- `none` is `NULL`. -/
def cell : Option Int → Value
  | some i => .int i
  | none => .null

def rowsOf (xs : List (Option Int)) : List Row := xs.map fun x => [cell x]

/-- A single-column table of nullable `i64`. -/
def col (xs : List (Option Int)) : Rel := .read [N] none (rowsOf xs)

def ints (xs : List Int) : Rel := col (xs.map some)

/-- Multiset equality of an evaluation result with the expected records. -/
def bagEq (r : Option (List Row)) (expected : List Row) : Bool :=
  match r with
  | some rows => rows.isPerm expected
  | none => false

/-! ## Set operations (`logical_relations.md`, "Set Operation Types") -/

example : bagEq (Rel.eval (.set .minusPrimary (ints [1, 2, 2, 3, 3, 3, 4]) [ints [1, 2], ints [3]]))
    (rowsOf [some 4]) := by decide

example : bagEq
    (Rel.eval (.set .minusPrimaryAll (ints [1, 2, 2, 3, 3, 3, 3]) [ints [1, 2, 3, 4], ints [3]]))
    (rowsOf [some 2, some 3, some 3]) := by decide

example : bagEq (Rel.eval (.set .minusMultiset (ints [1, 2, 3, 4]) [ints [1, 2], ints [1, 2, 3]]))
    (rowsOf [some 3, some 4]) := by decide

example : bagEq
    (Rel.eval (.set .intersectionPrimary (ints [1, 2, 2, 3, 3, 3, 4]) [ints [1, 2, 3, 5], ints [2, 3, 6]]))
    (rowsOf [some 1, some 2, some 3]) := by decide

example : bagEq
    (Rel.eval (.set .intersectionMultiset (ints [1, 2, 3, 4]) [ints [2, 3], ints [3, 4]]))
    (rowsOf [some 3]) := by decide

example : bagEq
    (Rel.eval (.set .intersectionMultisetAll (ints [1, 2, 2, 3, 3, 3, 4])
      [ints [1, 2, 3, 3, 5], ints [2, 3, 3, 6]]))
    (rowsOf [some 2, some 3, some 3]) := by decide

example : bagEq (Rel.eval (.set .unionDistinct (ints [1, 2, 2, 3, 3, 3, 4]) [ints [2, 3, 5], ints [1, 6]]))
    (rowsOf [some 1, some 2, some 3, some 4, some 5, some 6]) := by decide

example : bagEq (Rel.eval (.set .unionAll (ints [1, 2, 2, 3, 3, 3, 4]) [ints [2, 3, 5], ints [1, 6]]))
    (rowsOf ([1, 2, 2, 3, 3, 3, 4, 2, 3, 5, 1, 6].map some)) := by decide

/-! "For set operations, NULL matches NULL." -/

example : bagEq (Rel.eval (.set .minusPrimary (col [none, some 1, some 3]) [col [none, some 2, some 4]]))
    (rowsOf [some 1, some 3]) := by decide

example : bagEq
    (Rel.eval (.set .intersectionPrimary (col [none, some 1, some 3]) [col [none, some 2, some 3]]))
    (rowsOf [none, some 3]) := by decide

example : bagEq
    (Rel.eval (.set .unionDistinct (col [none, some 1, some 3]) [col [none, some 2, some 4]]))
    (rowsOf [none, some 1, some 2, some 3, some 4]) := by decide

/-! "Output Type Derivation Examples": R is required, N is nullable. -/

def in1 : Schema := [R, R, R, R, N, N, N, N]
def in2 : Schema := [R, R, N, N, R, R, N, N]
def in3 : Schema := [R, N, R, N, R, N, R, N]

def setSchema (op : SetOp) : Option Schema :=
  Rel.schema (.set op (.read in1 none []) [.read in2 none [], .read in3 none []])

example : setSchema .minusPrimary = some [R, R, R, R, N, N, N, N] := by decide
example : setSchema .minusPrimaryAll = some [R, R, R, R, N, N, N, N] := by decide
example : setSchema .minusMultiset = some [R, R, R, R, N, N, N, N] := by decide
example : setSchema .intersectionPrimary = some [R, R, R, R, R, N, N, N] := by decide
example : setSchema .intersectionMultiset = some [R, R, R, R, R, R, R, N] := by decide
example : setSchema .intersectionMultisetAll = some [R, R, R, R, R, R, R, N] := by decide
example : setSchema .unionDistinct = some [R, N, N, N, N, N, N, N] := by decide
example : setSchema .unionAll = some [R, N, N, N, N, N, N, N] := by decide

/-- Set inputs must agree on field types (nullability may vary). -/
example : Rel.schema (.set .unionAll (.read [R] none []) [.read [.prim .i32 false] none []]) = none := by
  decide

/-- A set operation needs at least two inputs. -/
example : Rel.schema (.set .unionAll (.read [R] none []) []) = none := by decide

/-! ## Join output nullability ("Join Types" table) -/

def B : Ty := boolTy true

example : JoinType.outputSchema .inner [R] [R] = [R, R] := by decide
example : JoinType.outputSchema .outer [R] [R] = [N, N] := by decide
example : JoinType.outputSchema .left [R] [R] = [R, N] := by decide
example : JoinType.outputSchema .right [R] [R] = [N, R] := by decide
example : JoinType.outputSchema .leftSemi [R] [N, N] = [R] := by decide
example : JoinType.outputSchema .rightSemi [N, N] [R] = [R] := by decide
example : JoinType.outputSchema .leftAnti [R] [N, N] = [R] := by decide
example : JoinType.outputSchema .rightAnti [N, N] [R] = [R] := by decide
example : JoinType.outputSchema .leftSingle [R] [R] = [R, N] := by decide
example : JoinType.outputSchema .rightSingle [R] [R] = [N, R] := by decide
example : JoinType.outputSchema .leftMark [R] [R, R] = [R, B] := by decide
example : JoinType.outputSchema .rightMark [R, R] [R] = [R, B] := by decide

/-! ## Join semantics -/

/-- `left.0 = right.0` over two single-column inputs. -/
def keyEq : Expr := .eq (.field 0) (.field 1)

def lrow (l r : Option Int) : Row := [cell l, cell r]

def joinOf (t : JoinType) (l r : List (Option Int)) : Option (List Row) :=
  Rel.eval (.join (col l) (col r) keyEq none t)

example : bagEq (joinOf .inner [some 1, some 2, none] [some 2, some 2, none])
    [lrow (some 2) (some 2), lrow (some 2) (some 2)] := by decide

example : bagEq (joinOf .left [some 1, some 2] [some 2, some 3])
    [lrow (some 1) none, lrow (some 2) (some 2)] := by decide

example : bagEq (joinOf .right [some 1, some 2] [some 2, some 3])
    [lrow (some 2) (some 2), lrow none (some 3)] := by decide

example : bagEq (joinOf .outer [some 1, some 2] [some 2, some 3])
    [lrow (some 1) none, lrow (some 2) (some 2), lrow none (some 3)] := by decide

example : bagEq (joinOf .leftSemi [some 1, some 2, some 2] [some 2, some 2])
    (rowsOf [some 2, some 2]) := by decide

example : bagEq (joinOf .leftAnti [some 1, some 2, none] [some 2]) (rowsOf [some 1, none]) := by decide

example : bagEq (joinOf .rightAnti [some 2] [some 1, some 2]) (rowsOf [some 1]) := by decide

example : bagEq (joinOf .leftSingle [some 1, some 2] [some 2, some 3])
    [lrow (some 1) none, lrow (some 2) (some 2)] := by decide

/-- "If any left records match multiple right records, it is a runtime error." -/
example : joinOf .leftSingle [some 2] [some 2, some 2] = none := by decide

/-- Mark join: `true` with a match; `null` when the condition is only ever
`null` or `false` with at least one `null`; `false` otherwise. -/
example : joinOf .leftMark [some 1, some 2, none] [some 2, none] =
    some [[.int 1, .null], [.int 2, .bool true], [.null, .null]] := by decide

example : joinOf .leftMark [some 1] [some 2] = some [[.int 1, .bool false]] := by decide

example : joinOf .leftMark [some 1] [] = some [[.int 1, .bool false]] := by decide

/-- The post-join filter is evaluated against the direct output (here the
right column of a left join, which is `null` for non-matching records). -/
example : Rel.eval (.join (col [some 1, some 2]) (col [some 2]) keyEq
    (some (.not (.isNull (.field 1)))) .left) = some [lrow (some 2) (some 2)] := by decide

/-! ## Kleene logic (`functions_boolean.yaml`) -/

example : kleeneOr (.bool true) .null = some (.bool true) := by decide
example : kleeneOr .null (.bool true) = some (.bool true) := by decide
example : kleeneOr (.bool false) .null = some .null := by decide
example : kleeneOr .null (.bool false) = some .null := by decide
example : kleeneOr .null .null = some .null := by decide
example : kleeneAnd (.bool true) .null = some .null := by decide
example : kleeneAnd .null (.bool true) = some .null := by decide
example : kleeneAnd (.bool false) .null = some (.bool false) := by decide
example : kleeneAnd .null (.bool false) = some (.bool false) := by decide
example : kleeneAnd .null .null = some .null := by decide

/-- `equal`: "If either/both of x and y are null, null is returned." -/
example : nullableEq .null .null = .null := by decide

/-! ## Expression typing (`MIRROR` / `DECLARED_OUTPUT`) -/

example : Expr.typeOf [R, N] (.eq (.field 0) (.field 1)) = some (boolTy true) := by decide
example : Expr.typeOf [R, R] (.eq (.field 0) (.field 1)) = some (boolTy false) := by decide
example : Expr.typeOf [N] (.isNull (.field 0)) = some (boolTy false) := by decide
example : Expr.typeOf [R, .prim .string false] (.eq (.field 0) (.field 1)) = none := by decide
example : Expr.typeOf [R] (.field 1) = none := by decide
/-- Only the outermost nullability is ignored when matching argument types. -/
example : Expr.typeOf [.list R false, .list N true] (.eq (.field 0) (.field 1)) = none := by decide
example : Expr.typeOf [.list R false, .list R true] (.eq (.field 0) (.field 1)) =
    some (boolTy true) := by decide

/-! ## Filter: only `true` keeps a record -/

example : Rel.eval (.filter (col [some 1, some 2, none]) (.lt (.field 0) (.lit (.int 2) R))) =
    some (rowsOf [some 1]) := by decide

/-- A filter condition must be boolean. -/
example : Rel.schema (.filter (col [some 1]) (.field 0)) = none := by decide

/-! ## Read: the filter is interpreted against the base schema -/

example : Rel.eval (.read [N, N] (some (.eq (.field 1) (.lit (.int 0) R)))
    [[.int 1, .int 0], [.int 2, .int 1]] (some [0])) = some [[.int 1]] := by decide

/-- Virtual table values must conform to the base schema. -/
example : Rel.schema (.read [R] none [[.null]]) = none := by decide
example : Rel.schema (.read [.prim .i8 false] none [[.int 128]]) = none := by decide
example : Rel.schema (.read [.prim (.decimal 39 0) false] none []) = none := by decide
example : Rel.schema (.read [.prim (.decimal 3 2) false] none [[.int 999]]) =
    some [.prim (.decimal 3 2) false] := by decide
example : Rel.schema (.read [.prim (.decimal 3 2) false] none [[.int 1000]]) = none := by decide

/-! ## Project and emit -/

example : Rel.schema (.project (.read [R, N] none []) [.isNull (.field 1)] (some [2, 0])) =
    some [boolTy false, R] := by decide

example : Rel.eval (.project (.read [R, N] none [[.int 7, .null]]) [.isNull (.field 1)] (some [2, 0])) =
    some [[.bool true, .int 7]] := by decide

/-- Emit indices must refer to direct output fields. -/
example : Rel.schema (.project (.read [R] none []) [.field 0] (some [2])) = none := by decide

/-- A project needs at least one expression. -/
example : Rel.schema (.project (.read [R] none []) []) = none := by decide

/-! ## Fetch: offset and count -/

example : Rel.eval (.fetch (ints [1, 2, 3, 4, 5]) 1 (some 2)) = some (rowsOf [some 2, some 3]) := by
  decide
example : Rel.eval (.fetch (ints [1, 2, 3]) 1 none) = some (rowsOf [some 2, some 3]) := by decide
example : Rel.eval (.fetch (ints [1, 2, 3]) 5 (some 1)) = some [] := by decide

/-! ## Sort: direction and null placement (`basics.md`, "Ordering Directions") -/

def sortedBy (d : SortDirection) : Option (List Row) :=
  Rel.eval (.sort (col [some 2, none, some 1, some 3]) [⟨.field 0, d⟩])

example : sortedBy .ascNullsFirst = some (rowsOf [none, some 1, some 2, some 3]) := by decide
example : sortedBy .ascNullsLast = some (rowsOf [some 1, some 2, some 3, none]) := by decide
example : sortedBy .descNullsFirst = some (rowsOf [none, some 3, some 2, some 1]) := by decide
example : sortedBy .descNullsLast = some (rowsOf [some 3, some 2, some 1, none]) := by decide

/-- Later sort fields only order records within ties of earlier ones; the sort is stable. -/
example : Rel.eval (.sort (.read [R, R] none [[.int 1, .int 9], [.int 0, .int 5], [.int 1, .int 3],
      [.int 0, .int 5]])
    [⟨.field 0, .ascNullsLast⟩, ⟨.field 1, .descNullsLast⟩]) =
    some [[.int 0, .int 5], [.int 0, .int 5], [.int 1, .int 9], [.int 1, .int 3]] := by decide

/-! ## Aggregate -/

/-- `(k, v)` input with a nullable `v`. -/
def kv : Rel :=
  .read [R, N] none [[.int 1, .int 10], [.int 1, .null], [.int 2, .int 5], [.int 1, .int 7]]

/-- `SELECT k, count(v), min(v), max(v), count(*) GROUP BY k`. -/
example : bagEq (Rel.eval (.aggregate kv [.field 0] [[0]]
      [.count (.field 1), .min (.field 1), .max (.field 1), .countStar]))
    [[.int 1, .int 2, .int 7, .int 10, .int 3], [.int 2, .int 1, .int 5, .int 5, .int 1]] := by
  decide

example : Rel.schema (.aggregate kv [.field 0] [[0]] [.count (.field 1), .min (.field 1)]) =
    some [R, R, N] := by decide

/-- Only measures: all records are folded into one, even when there are none. -/
example : Rel.eval (.aggregate (.read [R] none []) [] [] [.countStar, .max (.field 0)]) =
    some [[.int 0, .null]] := by decide

/-- Only grouping expressions: `SELECT DISTINCT`. -/
example : bagEq (Rel.eval (.aggregate (ints [3, 1, 3, 1, 2]) [.field 0] [[0]] []))
    (rowsOf [some 1, some 2, some 3]) := by decide

/-- Zero output columns is invalid. -/
example : Rel.schema (.aggregate kv [] [] []) = none := by decide

/-- Every grouping expression must appear in some grouping set. -/
example : Rel.schema (.aggregate kv [.field 0, .field 1] [[0]] []) = none := by decide

/-- `GROUP BY ROLLUP(k)`: grouping sets `[[0], []]`. The grouping column
becomes nullable and an `i32` grouping-set index is appended. -/
example : Rel.schema (.aggregate kv [.field 0] [[0], []] [.countStar]) =
    some [N, R, .prim .i32 false] := by decide

example : bagEq (Rel.eval (.aggregate kv [.field 0] [[0], []] [.countStar]))
    [[.int 1, .int 3, .int 0], [.int 2, .int 1, .int 0], [.null, .int 4, .int 1]] := by decide

/-- `sum` ignores nulls; an `i64` overflow is a runtime error (`overflow: ERROR`). -/
example : bagEq (Rel.eval (.aggregate kv [.field 0] [[0]] [.sum (.field 1)]))
    [[.int 1, .int 17], [.int 2, .int 5]] := by decide

example : Rel.eval (.aggregate (ints [i64Max, 1]) [] [] [.sum (.field 0)]) = none := by decide

/-! ## Window functions (`window_functions.md`) -/

def S : Ty := .prim .string false

def lit (n : Int) : Expr := .lit (.int n) R

def win (fn : WindowFn) (bt : BoundsType) (lo hi : Bound := .unbounded) : WindowRelFunction :=
  ⟨fn, bt, lo, hi⟩

def sumOf (i : Nat) : WindowFn := .aggregate (.sum (.field i))

def countAll : WindowFn := .aggregate .countStar

def asc (i : Nat) : SortField := ⟨.field i, .ascNullsLast⟩

/-- The values of one column for every record. -/
def column (r : Rel) (i : Nat) : Option (List Value) :=
  (Rel.eval r).map fun rows => rows.map (·.getD i .null)

/-! ### Partitions, peer groups, and frames -/

/-- The example table: `team`, `score`, `amount`, rows A to F. -/
def teams : Rel := .read [S, R, R] none
  [[.str "North", .int 10, .int 2], [.str "North", .int 20, .int 3], [.str "North", .int 20, .int 5],
   [.str "North", .int 30, .int 7], [.str "North", .int 50, .int 11], [.str "South", .int 20, .int 100]]

/-- `SUM(amount)` partitioned by `team`, ordered by `score`, over the six
frames of the example. -/
def teamFrames : Rel := .window teams
  [win (sumOf 2) .rows .currentRow .currentRow,
   win (sumOf 2) .range .currentRow .currentRow,
   win (sumOf 2) .rows (.preceding (lit 1)) .currentRow,
   win (sumOf 2) .range (.preceding (lit 10)) .currentRow,
   win (sumOf 2) .rows .currentRow (.following (lit 1)),
   win (sumOf 2) .range .currentRow (.following (lit 10))]
  [.field 0] [asc 1]

/-- For current row C the six frames sum to 5, 8, 8, 10, 12, 15. -/
example : (Rel.eval teamFrames).bind (·[2]?) =
    some [.str "North", .int 20, .int 5, .int 5, .int 8, .int 8, .int 10, .int 12, .int 15] := by
  decide

/-- Row F has the score of B and C, but is alone in its partition. -/
example : (Rel.eval teamFrames).bind (·[5]?) =
    some ([.str "North", .int 20, .int 100].set 0 (.str "South") ++ List.replicate 6 (.int 100)) := by
  decide

/-- `SUM` is nullable: an empty frame yields `null`. -/
example : Rel.schema teamFrames = some ([S, R, R] ++ List.replicate 6 N) := by decide

/-- Without partitioning and ordering, every frame bound spans the whole input. -/
example : column (.window (ints [1, 2, 3]) [win (sumOf 0) .rows] [] []) 1 =
    some [.int 6, .int 6, .int 6] := by decide

/-! ### Frame bounds -/

/-- "A boundary value need not occur in the input": current score 20 and
`Preceding(7)` through `CurrentRow` frames the scores 13 through 20. -/
example : column (.window (ints [10, 13, 20, 20, 25])
      [win countAll .range (.preceding (lit 7)) .currentRow] [] [asc 0]) 1 =
    some [.int 1, .int 2, .int 3, .int 3, .int 3] := by decide

/-- An empty frame: at the last record, `Following(1)` through `Following(2)`
frames nothing, so `SUM` yields `null` and `COUNT(*)` zero. -/
example : column (.window (ints [1, 2, 3])
      [win (sumOf 0) .rows (.following (lit 1)) (.following (lit 2))] [] [asc 0]) 1 =
    some [.int 5, .int 3, .null] := by decide

example : column (.window (ints [1, 2, 3])
      [win countAll .rows (.following (lit 1)) (.following (lit 2))] [] [asc 0]) 1 =
    some [.int 2, .int 1, .int 0] := by decide

/-- A lower bound after the upper bound frames nothing. -/
example : column (.window (ints [1, 2, 3])
      [win countAll .rows (.following (lit 2)) (.following (lit 1))] [] [asc 0]) 1 =
    some [.int 0, .int 0, .int 0] := by decide

/-- `RANGE` `Preceding` means earlier in the declared ordering: higher
values when descending. -/
example : column (.window (ints [10, 20, 30])
      [win (sumOf 0) .range (.preceding (lit 10)) .currentRow] [] [asc 0]) 1 =
    some [.int 10, .int 30, .int 50] := by decide

example : column (.window (ints [10, 20, 30])
      [win (sumOf 0) .range (.preceding (lit 10)) .currentRow] [] [⟨.field 0, .descNullsLast⟩]) 1 =
    some [.int 30, .int 50, .int 30] := by decide

/-- A `null` current ordering value makes a `RANGE` offset `CurrentRow`, so
the `null` records frame each other; offsets around a non-null value never
reach `null` records. -/
example : column (.window (col [some 1, none, none, some 5])
      [win countAll .range (.preceding (lit 10)) (.following (lit 10))] [] [asc 0]) 1 =
    some [.int 2, .int 2, .int 2, .int 2] := by decide

/-- A non-literal offset evaluating to zero is `CurrentRow`. -/
example : column (.window (.read [R, R] none [[.int 1, .int 0], [.int 1, .int 0], [.int 2, .int 0]])
      [win countAll .range (.preceding (.field 1)) .currentRow,
       win countAll .rows (.preceding (.field 1)) .currentRow] [] [asc 0]) 2 =
    some [.int 2, .int 2, .int 1] := by decide

/-- A negative or `null` offset is a runtime error. -/
example : Rel.eval (.window (col [some 1, some (-1)])
      [win countAll .rows (.preceding (.field 0)) .currentRow] [] [asc 0]) = none := by decide

example : Rel.eval (.window (col [some 1, none])
      [win countAll .rows (.preceding (.field 0)) .currentRow] [] [asc 0]) = none := by decide

/-! ### Validity -/

/-- `BOUNDS_TYPE_UNSPECIFIED` is rejected. -/
example : Rel.schema (.window (ints [1]) [win countAll .unspecified] [] []) = none := by decide

/-- At least one window function is required. -/
example : Rel.schema (.window (ints [1]) [] [] []) = none := by decide

/-- `ROWS` offsets must be `i64`. -/
example : Rel.schema (.window (ints [1])
    [win countAll .rows (.preceding (.lit (.int 1) (.prim .i32 false)))] [] [asc 0]) = none := by
  decide

/-- A statically-known zero offset must be `CurrentRow`. -/
example : Rel.schema (.window (ints [1]) [win countAll .rows (.preceding (lit 0))] [] [asc 0]) =
    none := by decide

/-- `RANGE` offsets need exactly one ordering expression. -/
example : Rel.schema (.window kv [win countAll .range (.preceding (lit 1))] [] [asc 0, asc 1]) =
    none := by decide

example : Rel.schema (.window kv [win countAll .range (.preceding (lit 1))] [] []) = none := by
  decide

/-- Without offsets, `RANGE` accepts several ordering expressions. -/
example : Rel.schema (.window kv [win countAll .range .unbounded .currentRow] [] [asc 0, asc 1]) =
    some [R, N, R] := by decide

/-- `RANGE` needs `add(T, D) -> T`: an `i32` ordering takes an `i32` offset,
not an `i64` one. -/
def i32s : Rel := .read [.prim .i32 false] none [[.int 1], [.int 2]]

example : Rel.schema (.window i32s [win countAll .range (.preceding (lit 1))] [] [asc 0]) = none := by
  decide

example : Rel.schema (.window i32s
    [win countAll .range (.preceding (.lit (.int 1) (.prim .i32 false)))] [] [asc 0]) =
    some [.prim .i32 false, R] := by decide

/-! ### Ranking and value functions -/

/-- `row_number`, `rank`, and `dense_rank` over scores 10, 20, 20, 30. Ranking
functions ignore the frame. -/
def ranks : Rel := .window (ints [10, 20, 20, 30])
  [win .rowNumber .rows, win .rank .rows .currentRow .currentRow, win .denseRank .range]
  [] [asc 0]

example : column ranks 1 = some [.int 1, .int 2, .int 3, .int 4] := by decide
example : column ranks 2 = some [.int 1, .int 2, .int 2, .int 4] := by decide
example : column ranks 3 = some [.int 1, .int 2, .int 2, .int 3] := by decide

/-- `first_value` / `last_value` see the frame in partition order. -/
example : column (.window (ints [30, 10, 20])
      [win (.firstValue (.field 0)) .rows .unbounded .currentRow] [] [asc 0]) 1 =
    some [.int 10, .int 10, .int 10] := by decide

example : column (.window (ints [30, 10, 20])
      [win (.lastValue (.field 0)) .rows .unbounded .currentRow] [] [asc 0]) 1 =
    some [.int 30, .int 10, .int 20] := by decide

/-- A non-nullable `i64` column. -/
def required : Rel := .read [R] none [[.int 1], [.int 2]]

/-- On an empty frame `first_value` yields `null` even for a non-nullable
argument, so its result type must be nullable. -/
example : column (.window required
      [win (.firstValue (.field 0)) .rows (.following (lit 1)) (.following (lit 1))] [] [asc 0]) 1 =
    some [.int 2, .null] := by decide

example : Rel.schema (.window required [win (.firstValue (.field 0)) .rows] [] []) =
    some [R, N] := by decide

end Substrait.Examples
