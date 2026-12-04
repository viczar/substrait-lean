-- SPDX-License-Identifier: Apache-2.0
import Lean.Data.Json
import Substrait

/-!
# Conformance corpus exporter & randomized plan fuzzer

Usage:
  lake exe export-corpus                  # deterministic hand-crafted corpus
  lake exe export-corpus --fuzz 300       # 300 random plans + 300 random decimal vectors
  lake exe export-corpus --fuzz 500 --seed 12345

Every expected output schema is computed directly by `Rel.schema` (proven sound
by `Rel.eval_sound`), and every expected decimal `(P, S)` by `Substrait.Decimal`.
-/

open Lean Substrait Substrait.Decimal

namespace ExportCorpus

/-! ## ProtoJSON serializer -/

def nullStr (n : Bool) : String :=
  if n then "NULLABILITY_NULLABLE" else "NULLABILITY_REQUIRED"

def tyShort : Ty → String
  | .prim .boolean n => if n then "bool?" else "bool"
  | .prim .i8 n => if n then "i8?" else "i8"
  | .prim .i16 n => if n then "i16?" else "i16"
  | .prim .i32 n => if n then "i32?" else "i32"
  | .prim .i64 n => if n then "i64?" else "i64"
  | .prim .string n => if n then "string?" else "string"
  | .prim .date n => if n then "date?" else "date"
  | .prim (.varchar l) n => s!"varchar{if n then "?" else ""}<{l}>"
  | .prim (.decimal p s) n => s!"dec{if n then "?" else ""}<{p},{s}>"
  | .struct fs n =>
      let inner := String.intercalate "," (fs.map tyShort)
      s!"struct{if n then "?" else ""}<{inner}>"
  | .list e n => s!"list{if n then "?" else ""}<{tyShort e}>"

partial def tyToProtoJson : Ty → Json
  | .prim .boolean n => Json.mkObj [("bool", Json.mkObj [("nullability", nullStr n)])]
  | .prim .i8 n => Json.mkObj [("i8", Json.mkObj [("nullability", nullStr n)])]
  | .prim .i16 n => Json.mkObj [("i16", Json.mkObj [("nullability", nullStr n)])]
  | .prim .i32 n => Json.mkObj [("i32", Json.mkObj [("nullability", nullStr n)])]
  | .prim .i64 n => Json.mkObj [("i64", Json.mkObj [("nullability", nullStr n)])]
  | .prim .string n => Json.mkObj [("string", Json.mkObj [("nullability", nullStr n)])]
  | .prim .date n => Json.mkObj [("date", Json.mkObj [("nullability", nullStr n)])]
  | .prim (.varchar l) n =>
      Json.mkObj [("varchar", Json.mkObj [("length", l), ("nullability", nullStr n)])]
  | .prim (.decimal p s) n =>
      Json.mkObj [("decimal", Json.mkObj [("precision", p), ("scale", s), ("nullability", nullStr n)])]
  | .struct fs n =>
      Json.mkObj [("struct", Json.mkObj [("types", Json.arr (fs.map tyToProtoJson).toArray),
        ("nullability", nullStr n)])]
  | .list e n =>
      Json.mkObj [("list", Json.mkObj [("type", tyToProtoJson e), ("nullability", nullStr n)])]

def emitToProtoJson : Emit → Json
  | none => Json.mkObj [("direct", Json.mkObj [])]
  | some m => Json.mkObj [("emit", Json.mkObj [("outputMapping", Json.arr (m.map toJson).toArray)])]

def fieldNames (n : Nat) : List String := (List.range n).map fun i => s!"c{i}"
partial def tyNameCount : Ty → Nat
  | .struct fs _ => 1 + (fs.map tyNameCount).foldl (· + ·) 0
  | _ => 1

def schemaNameCount (s : Schema) : Nat :=
  (s.map tyNameCount).foldl (· + ·) 0

partial def valueToLiteralJson : Ty → Value → Json
  | t, .null =>
      Json.mkObj [("literal", Json.mkObj [("null", tyToProtoJson t), ("nullable", true)])]
  | .prim .boolean n, .bool b =>
      Json.mkObj [("literal", Json.mkObj [("boolean", b), ("nullable", n)])]
  | .prim .i8 n, .int i =>
      Json.mkObj [("literal", Json.mkObj [("i8", i), ("nullable", n)])]
  | .prim .i16 n, .int i =>
      Json.mkObj [("literal", Json.mkObj [("i16", i), ("nullable", n)])]
  | .prim .i32 n, .int i =>
      Json.mkObj [("literal", Json.mkObj [("i32", i), ("nullable", n)])]
  | .prim .i64 n, .int i =>
      Json.mkObj [("literal", Json.mkObj [("i64", toString i), ("nullable", n)])]
  | .prim .date n, .int i =>
      Json.mkObj [("literal", Json.mkObj [("date", i), ("nullable", n)])]
  | .prim .string n, .str s =>
      Json.mkObj [("literal", Json.mkObj [("string", s), ("nullable", n)])]
  | .prim (.varchar _) n, .str s =>
      Json.mkObj [("literal", Json.mkObj [("varChar", Json.mkObj [("value", s), ("length", s.length)]), ("nullable", n)])]
  | t, _ =>
      Json.mkObj [("literal", Json.mkObj [("null", tyToProtoJson t), ("nullable", true)])]

partial def valueToExpectedJson : Value → Json
  | .null => Json.null
  | .bool b => toJson b
  | .int i => toJson i
  | .str s => toJson s
  | .struct fs => Json.arr (fs.map valueToExpectedJson).toArray
  | .list es => Json.arr (es.map valueToExpectedJson).toArray


def scalarCall (fref : Nat) (args : List Json) (outTy : Ty) : Json :=
  Json.mkObj [("scalarFunction", Json.mkObj [
    ("functionReference", fref),
    ("arguments", Json.arr (args.map fun a => Json.mkObj [("value", a)]).toArray),
    ("outputType", tyToProtoJson outTy)])]

partial def exprToProtoJson (s : Schema) : Expr → Json
  | .lit .null t => Json.mkObj [("literal", Json.mkObj [("null", tyToProtoJson t), ("nullable", true)])]
  | .lit (.bool b) (.prim .boolean n) =>
      Json.mkObj [("literal", Json.mkObj [("boolean", b), ("nullable", n)])]
  | .lit (.int i) (.prim .i64 n) =>
      Json.mkObj [("literal", Json.mkObj [("i64", toString i), ("nullable", n)])]
  | .lit (.int i) (.prim .i32 n) =>
      Json.mkObj [("literal", Json.mkObj [("i32", i), ("nullable", n)])]
  | .lit (.int i) (.prim .date n) =>
      Json.mkObj [("literal", Json.mkObj [("date", i), ("nullable", n)])]
  | .lit (.str str) (.prim .string n) =>
      Json.mkObj [("literal", Json.mkObj [("string", str), ("nullable", n)])]
  | .lit _ _ => Json.mkObj [("literal", Json.mkObj [("boolean", true), ("nullable", false)])]
  | .field i =>
      Json.mkObj [("selection", Json.mkObj [
        ("directReference", Json.mkObj [("structField", Json.mkObj [("field", i)])]),
        ("rootReference", Json.mkObj [])])]
  | .and a b =>
      let outTy := (Expr.typeOf s (.and a b)).getD (.prim .boolean true)
      scalarCall 6 [exprToProtoJson s a, exprToProtoJson s b] outTy
  | .or a b =>
      let outTy := (Expr.typeOf s (.or a b)).getD (.prim .boolean true)
      scalarCall 7 [exprToProtoJson s a, exprToProtoJson s b] outTy
  | .not a =>
      let outTy := (Expr.typeOf s (.not a)).getD (.prim .boolean true)
      scalarCall 8 [exprToProtoJson s a] outTy
  | .eq a b =>
      let outTy := (Expr.typeOf s (.eq a b)).getD (.prim .boolean true)
      scalarCall 1 [exprToProtoJson s a, exprToProtoJson s b] outTy
  | .lt a b =>
      let outTy := (Expr.typeOf s (.lt a b)).getD (.prim .boolean true)
      scalarCall 9 [exprToProtoJson s a, exprToProtoJson s b] outTy
  | .isNull a =>
      scalarCall 10 [exprToProtoJson s a] (.prim .boolean false)

def joinTypeStr : JoinType → String
  | .inner => "JOIN_TYPE_INNER"
  | .outer => "JOIN_TYPE_OUTER"
  | .left => "JOIN_TYPE_LEFT"
  | .right => "JOIN_TYPE_RIGHT"
  | .leftSemi => "JOIN_TYPE_LEFT_SEMI"
  | .rightSemi => "JOIN_TYPE_RIGHT_SEMI"
  | .leftAnti => "JOIN_TYPE_LEFT_ANTI"
  | .rightAnti => "JOIN_TYPE_RIGHT_ANTI"
  | .leftSingle => "JOIN_TYPE_LEFT_SINGLE"
  | .rightSingle => "JOIN_TYPE_RIGHT_SINGLE"
  | .leftMark => "JOIN_TYPE_LEFT_MARK"
  | .rightMark => "JOIN_TYPE_RIGHT_MARK"

def setOpStr : SetOp → String
  | .minusPrimary => "SET_OP_MINUS_PRIMARY"
  | .minusPrimaryAll => "SET_OP_MINUS_PRIMARY_ALL"
  | .minusMultiset => "SET_OP_MINUS_MULTISET"
  | .intersectionPrimary => "SET_OP_INTERSECTION_PRIMARY"
  | .intersectionMultiset => "SET_OP_INTERSECTION_MULTISET"
  | .intersectionMultisetAll => "SET_OP_INTERSECTION_MULTISET_ALL"
  | .unionDistinct => "SET_OP_UNION_DISTINCT"
  | .unionAll => "SET_OP_UNION_ALL"

def sortDirStr : SortDirection → String
  | .ascNullsFirst => "SORT_DIRECTION_ASC_NULLS_FIRST"
  | .ascNullsLast => "SORT_DIRECTION_ASC_NULLS_LAST"
  | .descNullsFirst => "SORT_DIRECTION_DESC_NULLS_FIRST"
  | .descNullsLast => "SORT_DIRECTION_DESC_NULLS_LAST"

def measureToProtoJson (s : Schema) : Measure → Json
  | .countStar =>
      Json.mkObj [("measure", Json.mkObj [
        ("functionReference", 2),
        ("phase", "AGGREGATION_PHASE_INITIAL_TO_RESULT"),
        ("outputType", tyToProtoJson (.prim .i64 false))])]
  | .count e =>
      Json.mkObj [("measure", Json.mkObj [
        ("functionReference", 11),
        ("arguments", Json.arr #[Json.mkObj [("value", exprToProtoJson s e)]]),
        ("phase", "AGGREGATION_PHASE_INITIAL_TO_RESULT"),
        ("outputType", tyToProtoJson (.prim .i64 false))])]
  | .min e =>
      let outTy := (Measure.typeOf s (.min e)).getD (.prim .i64 true)
      Json.mkObj [("measure", Json.mkObj [
        ("functionReference", 3),
        ("arguments", Json.arr #[Json.mkObj [("value", exprToProtoJson s e)]]),
        ("phase", "AGGREGATION_PHASE_INITIAL_TO_RESULT"),
        ("outputType", tyToProtoJson outTy)])]
  | .max e =>
      let outTy := (Measure.typeOf s (.max e)).getD (.prim .i64 true)
      Json.mkObj [("measure", Json.mkObj [
        ("functionReference", 12),
        ("arguments", Json.arr #[Json.mkObj [("value", exprToProtoJson s e)]]),
        ("phase", "AGGREGATION_PHASE_INITIAL_TO_RESULT"),
        ("outputType", tyToProtoJson outTy)])]
  | .sum e =>
      Json.mkObj [("measure", Json.mkObj [
        ("functionReference", 4),
        ("arguments", Json.arr #[Json.mkObj [("value", exprToProtoJson s e)]]),
        ("phase", "AGGREGATION_PHASE_INITIAL_TO_RESULT"),
        ("outputType", tyToProtoJson (.prim .i64 true))])]

def boundToProtoJson (s : Schema) : Bound → Json
  | .unbounded => Json.mkObj [("unbounded", Json.mkObj [])]
  | .currentRow => Json.mkObj [("currentRow", Json.mkObj [])]
  | .preceding e => Json.mkObj [("preceding", Json.mkObj [("offsetExpr", exprToProtoJson s e)])]
  | .following e => Json.mkObj [("following", Json.mkObj [("offsetExpr", exprToProtoJson s e)])]

def boundsTypeStr : BoundsType → String
  | .unspecified => "BOUNDS_TYPE_UNSPECIFIED"
  | .rows => "BOUNDS_TYPE_ROWS"
  | .range => "BOUNDS_TYPE_RANGE"

def winFnToProtoJson (s : Schema) (sorts : List SortField) (f : WindowRelFunction) : Json :=
  let outTy := (f.typeOf s sorts).getD (.prim .i64 true)
  let (fref, args) :=
    match f.fn with
    | .rowNumber => (5, #[])
    | .rank => (13, #[])
    | .denseRank => (14, #[])
    | .aggregate .countStar => (2, #[])
    | .aggregate (.count e) => (11, #[Json.mkObj [("value", exprToProtoJson s e)]])
    | .aggregate (.min e) => (3, #[Json.mkObj [("value", exprToProtoJson s e)]])
    | .aggregate (.max e) => (12, #[Json.mkObj [("value", exprToProtoJson s e)]])
    | .aggregate (.sum e) => (4, #[Json.mkObj [("value", exprToProtoJson s e)]])
    | _ => (5, #[])
  Json.mkObj [
    ("functionReference", fref),
    ("arguments", Json.arr args),
    ("outputType", tyToProtoJson outTy),
    ("phase", "AGGREGATION_PHASE_INITIAL_TO_RESULT"),
    ("boundsType", boundsTypeStr f.boundsType),
    ("lowerBound", boundToProtoJson s f.lowerBound),
    ("upperBound", boundToProtoJson s f.upperBound)]

partial def relToProtoJson (useVirtual : Bool := false) : Rel → Json
  | .read base flt rows emit =>
      let readSource : String × Json :=
        if useVirtual then
          let exprRows := rows.map fun row =>
            let fields := (base.zip row).map fun (t, v) => valueToLiteralJson t v
            Json.mkObj [("fields", Json.arr fields.toArray)]
          ("virtualTable", Json.mkObj [("expressions", Json.arr exprRows.toArray)])
        else
          ("namedTable", Json.mkObj [("names", Json.arr #["t"])])
      let fields : List (String × Json) := [
        ("common", emitToProtoJson emit),
        ("baseSchema", Json.mkObj [
          ("names", Json.arr ((fieldNames (schemaNameCount base)).map toJson).toArray),
          ("struct", Json.mkObj [
            ("types", Json.arr (base.map tyToProtoJson).toArray),
            ("nullability", "NULLABILITY_REQUIRED")])]),
        readSource]
      let fields := match flt with
        | none => fields
        | some c => fields ++ [("filter", exprToProtoJson base c)]
      Json.mkObj [("read", Json.mkObj fields)]
  | .filter input c emit =>
      let s := input.schema.getD []
      Json.mkObj [("filter", Json.mkObj [
        ("common", emitToProtoJson emit),
        ("input", relToProtoJson useVirtual input),
        ("condition", exprToProtoJson s c)])]
  | .project input es emit =>
      let s := input.schema.getD []
      Json.mkObj [("project", Json.mkObj [
        ("common", emitToProtoJson emit),
        ("input", relToProtoJson useVirtual input),
        ("expressions", Json.arr (es.map (exprToProtoJson s)).toArray)])]
  | .cross l r emit =>
      Json.mkObj [("cross", Json.mkObj [
        ("common", emitToProtoJson emit),
        ("left", relToProtoJson useVirtual l),
        ("right", relToProtoJson useVirtual r)])]
  | .join l r c post t emit =>
      let ls := l.schema.getD []
      let rs := r.schema.getD []
      let outS := t.outputSchema ls rs
      let fields : List (String × Json) := [
        ("common", emitToProtoJson emit),
        ("left", relToProtoJson useVirtual l),
        ("right", relToProtoJson useVirtual r),
        ("expression", exprToProtoJson (ls ++ rs) c),
        ("type", joinTypeStr t)]
      let fields := match post with
        | none => fields
        | some p => fields ++ [("postJoinFilter", exprToProtoJson outS p)]
      Json.mkObj [("join", Json.mkObj fields)]
  | .set op p ss emit =>
      Json.mkObj [("set", Json.mkObj [
        ("common", emitToProtoJson emit),
        ("inputs", Json.arr ((p :: ss).map (relToProtoJson useVirtual)).toArray),
        ("op", setOpStr op)])]
  | .fetch input off cnt emit =>
      let fields : List (String × Json) := [
        ("common", emitToProtoJson emit),
        ("input", relToProtoJson useVirtual input),
        ("offsetExpr", Json.mkObj [("literal", Json.mkObj [("i64", toString off), ("nullable", false)])])]
      let fields := match cnt with
        | none => fields
        | some c => fields ++ [("countExpr", Json.mkObj [("literal", Json.mkObj [("i64", toString c), ("nullable", false)])])]
      Json.mkObj [("fetch", Json.mkObj fields)]
  | .sort input sorts emit =>
      let s := input.schema.getD []
      Json.mkObj [("sort", Json.mkObj [
        ("common", emitToProtoJson emit),
        ("input", relToProtoJson useVirtual input),
        ("sorts", Json.arr (sorts.map fun sf => Json.mkObj [
          ("expr", exprToProtoJson s sf.expr),
          ("direction", sortDirStr sf.direction)]).toArray)])]
  | .aggregate input gexprs sets measures emit =>
      let s := input.schema.getD []
      Json.mkObj [("aggregate", Json.mkObj [
        ("common", emitToProtoJson emit),
        ("input", relToProtoJson useVirtual input),
        ("groupingExpressions", Json.arr (gexprs.map (exprToProtoJson s)).toArray),
        ("groupings", Json.arr (sets.map fun gs =>
          Json.mkObj [("expressionReferences", Json.arr (gs.map toJson).toArray)]).toArray),
        ("measures", Json.arr (measures.map (measureToProtoJson s)).toArray)])]
  | .window input fs parts sorts emit =>
      let s := input.schema.getD []
      Json.mkObj [("window", Json.mkObj [
        ("common", emitToProtoJson emit),
        ("input", relToProtoJson useVirtual input),
        ("windowFunctions", Json.arr (fs.map (winFnToProtoJson s sorts)).toArray),
        ("partitionExpressions", Json.arr (parts.map (exprToProtoJson s)).toArray),
        ("sorts", Json.arr (sorts.map fun sf => Json.mkObj [
          ("expr", exprToProtoJson s sf.expr),
          ("direction", sortDirStr sf.direction)]).toArray)])]


def wrapPlanJson (relJson : Json) (outNameCount : Nat) : Json :=
  Json.mkObj [
    ("version", Json.mkObj [("majorNumber", 0), ("minorNumber", 106), ("patchNumber", 0), ("producer", "substrait-lean")]),
    ("extensionUrns", Json.arr #[
      Json.mkObj [("extensionUrnAnchor", 1), ("urn", "extension:io.substrait:functions_comparison")],
      Json.mkObj [("extensionUrnAnchor", 2), ("urn", "extension:io.substrait:functions_aggregate_generic")],
      Json.mkObj [("extensionUrnAnchor", 3), ("urn", "extension:io.substrait:functions_arithmetic")],
      Json.mkObj [("extensionUrnAnchor", 4), ("urn", "extension:io.substrait:functions_boolean")]]),
    ("extensions", Json.arr #[
      Json.mkObj [("extensionFunction", Json.mkObj [("extensionUrnReference", 1), ("functionAnchor", 1), ("name", "equal:any_any")])],
      Json.mkObj [("extensionFunction", Json.mkObj [("extensionUrnReference", 2), ("functionAnchor", 2), ("name", "count:")])],
      Json.mkObj [("extensionFunction", Json.mkObj [("extensionUrnReference", 3), ("functionAnchor", 3), ("name", "min:i64")])],
      Json.mkObj [("extensionFunction", Json.mkObj [("extensionUrnReference", 3), ("functionAnchor", 4), ("name", "sum:i64")])],
      Json.mkObj [("extensionFunction", Json.mkObj [("extensionUrnReference", 3), ("functionAnchor", 5), ("name", "row_number:")])],
      Json.mkObj [("extensionFunction", Json.mkObj [("extensionUrnReference", 4), ("functionAnchor", 6), ("name", "and:bool")])],
      Json.mkObj [("extensionFunction", Json.mkObj [("extensionUrnReference", 4), ("functionAnchor", 7), ("name", "or:bool")])],
      Json.mkObj [("extensionFunction", Json.mkObj [("extensionUrnReference", 4), ("functionAnchor", 8), ("name", "not:bool")])],
      Json.mkObj [("extensionFunction", Json.mkObj [("extensionUrnReference", 1), ("functionAnchor", 9), ("name", "lt:any_any")])],
      Json.mkObj [("extensionFunction", Json.mkObj [("extensionUrnReference", 1), ("functionAnchor", 10), ("name", "is_null:any")])],
      Json.mkObj [("extensionFunction", Json.mkObj [("extensionUrnReference", 2), ("functionAnchor", 11), ("name", "count:any")])],
      Json.mkObj [("extensionFunction", Json.mkObj [("extensionUrnReference", 3), ("functionAnchor", 12), ("name", "max:i64")])],
      Json.mkObj [("extensionFunction", Json.mkObj [("extensionUrnReference", 3), ("functionAnchor", 13), ("name", "rank:")])],
      Json.mkObj [("extensionFunction", Json.mkObj [("extensionUrnReference", 3), ("functionAnchor", 14), ("name", "dense_rank:")])]]),
    ("relations", Json.arr #[
      Json.mkObj [("root", Json.mkObj [
        ("input", relJson),
        ("names", Json.arr ((fieldNames outNameCount).map toJson).toArray)])]])]

def planProtoJson (r : Rel) (useVirtual : Bool := false) : Json :=
  let outNames := (r.schema.map schemaNameCount).getD 1
  wrapPlanJson (relToProtoJson useVirtual r) outNames

def relCase (name : String) (r : Rel) : Json :=
  let expected :=
    match r.schema with
    | some s => Json.arr (s.map (fun t => toJson (tyShort t))).toArray
    | none => Json.null
  Json.mkObj [
    ("name", name),
    ("valid", r.schema.isSome),
    ("expectedSchema", expected),
    ("plan", planProtoJson r)]

def rawInvalidCase (name : String) (relJson : Json) (outNames : Nat := 1) : Json :=
  Json.mkObj [
    ("name", name),
    ("valid", false),
    ("expectedSchema", Json.null),
    ("plan", wrapPlanJson relJson outNames)]

def evalCase (name : String) (ordered : Bool) (r : Rel) : Json :=
  let expectedSchema :=
    match r.schema with
    | some s => Json.arr (s.map (fun t => toJson (tyShort t))).toArray
    | none => Json.null
  let expectedRows :=
    match r.eval with
    | some rows => Json.arr (rows.map fun row => Json.arr (row.map valueToExpectedJson).toArray).toArray
    | none => Json.null
  Json.mkObj [
    ("name", name),
    ("ordered", ordered),
    ("expectedSchema", expectedSchema),
    ("expectedRows", expectedRows),
    ("plan", planProtoJson r true)]

def decBinCase (op : String) (d1 d2 res : DecimalTy) : Json :=
  Json.mkObj [
    ("op", op),
    ("p1", d1.p), ("s1", d1.s), ("p2", d2.p), ("s2", d2.s),
    ("expectedP", res.p), ("expectedS", res.s)]

def decUnaryCase (op : String) (d res : DecimalTy) : Json :=
  Json.mkObj [
    ("op", op), ("p", d.p), ("s", d.s),
    ("expectedP", res.p), ("expectedS", res.s)]

/-! ## Deterministic hand-crafted corpus -/

def R : Ty := .prim .i64 false
def N : Ty := .prim .i64 true
def S : Ty := .prim .string false

def tbl (s : Schema) : Rel := .read s none []

def setP : Rel := tbl [R, R, R, R, N, N, N, N]
def setS1 : Rel := tbl [R, R, N, N, R, R, N, N]
def setS2 : Rel := tbl [R, N, R, N, R, N, R, N]

def joinCases : List Json :=
  let l := tbl [R]
  let r := tbl [S]
  let allTypes : List (String × JoinType) := [
    ("join_inner", .inner), ("join_outer", .outer),
    ("join_left", .left), ("join_right", .right),
    ("join_left_semi", .leftSemi), ("join_right_semi", .rightSemi),
    ("join_left_anti", .leftAnti), ("join_right_anti", .rightAnti),
    ("join_left_single", .leftSingle), ("join_right_single", .rightSingle),
    ("join_left_mark", .leftMark), ("join_right_mark", .rightMark)]
  (allTypes.map fun (nm, jt) => relCase nm (.join l r Expr.trueLit none jt)) ++
  [
    relCase "join_left_semi_post_filter" (.join l r Expr.trueLit (some (.isNull (.field 0))) .leftSemi),
    relCase "join_right_semi_post_filter" (.join l r Expr.trueLit (some (.isNull (.field 0))) .rightSemi),
    relCase "join_left_anti_post_filter" (.join l r Expr.trueLit (some (.isNull (.field 0))) .leftAnti),
    relCase "join_left_mark_post_filter" (.join l r Expr.trueLit (some (.isNull (.field 1))) .leftMark),
    relCase "join_right_mark_post_filter" (.join l r Expr.trueLit (some (.isNull (.field 1))) .rightMark)
  ]

def setCases : List Json :=
  let allOps : List (String × SetOp) := [
    ("set_union_all", .unionAll),
    ("set_union_distinct", .unionDistinct),
    ("set_intersection_primary", .intersectionPrimary),
    ("set_intersection_multiset", .intersectionMultiset),
    ("set_intersection_multiset_all", .intersectionMultisetAll),
    ("set_minus_primary", .minusPrimary),
    ("set_minus_primary_all", .minusPrimaryAll),
    ("set_minus_multiset", .minusMultiset)]
  allOps.map fun (nm, op) => relCase nm (.set op setP [setS1, setS2])

def aggCases : List Json :=
  let kv := tbl [R, N]
  let ab := tbl [R, S]
  [
    relCase "agg_group_by_k" (.aggregate kv [.field 0] [[0]] [.countStar, .min (.field 1)]),
    relCase "agg_global_count" (.aggregate kv [] [] [.countStar]),
    relCase "agg_rollup_k" (.aggregate kv [.field 0] [[0], []] [.countStar]),
    relCase "agg_grouping_sets_ab_a" (.aggregate ab [.field 0, .field 1] [[0, 1], [0]] [.countStar]),
    relCase "agg_grouping_sets_reversed_order" (.aggregate ab [.field 0, .field 1] [[1], [0]] [.countStar]),
    relCase "agg_invalid_unused_grouping_expr" (.aggregate kv [.field 0] [] [.countStar])
  ]

def emitAndWindowCases : List Json :=
  let l := tbl [R]
  let r := tbl [S]
  [
    relCase "project_emit_reorder" (.project (tbl [R, S]) [.field 0] (some [2, 1])),
    relCase "join_left_emit_right_only" (.join l r Expr.trueLit none .left (some [1])),
    relCase "cross_basic" (.cross l r),
    relCase "read_with_filter" (.read [R, N] (some (.not (.isNull (.field 1)))) []),
    relCase "sort_mixed_dirs" (.sort (tbl [R, N]) [⟨.field 0, .ascNullsFirst⟩, ⟨.field 1, .descNullsLast⟩]),
    relCase "fetch_offset_count" (.fetch (tbl [R, S]) 2 (some 5)),
    relCase "window_sum_and_row_number" (.window (tbl [R, R])
      [⟨.aggregate (.sum (.field 1)), .rows, .unbounded, .currentRow⟩,
       ⟨.rowNumber, .rows, .unbounded, .unbounded⟩]
      [] [⟨.field 0, .ascNullsLast⟩]),
    relCase "window_rank_and_dense_rank" (.window (tbl [R, N])
      [⟨.rank, .rows, .unbounded, .unbounded⟩,
       ⟨.denseRank, .rows, .unbounded, .unbounded⟩]
      [.field 0] [⟨.field 1, .ascNullsLast⟩])
  ]

/-! ## End-to-end execution differential test cases (VirtualTable + Rel.eval) -/

def evalCases : List Json :=
  let t3vl : Rel := .read [R, .prim .boolean true] none [
    [.int 1, .bool true],
    [.int 2, .bool false],
    [.int 3, .null]
  ]
  let tLeft : Rel := .read [R, S] none [
    [.int 1, .str "a"],
    [.int 2, .str "b"],
    [.int 3, .str "c"]
  ]
  let tRight : Rel := .read [R, S] none [
    [.int 1, .str "x"],
    [.int 1, .str "y"],
    [.int 4, .str "z"]
  ]
  let tRightNull : Rel := .read [N] none [[.int 1], [.null]]
  let tLeftNull : Rel := .read [N] none [[.int 1], [.int 2], [.null]]
  let tBagA : Rel := .read [N] none [[.int 1], [.int 1], [.int 1], [.int 2], [.null], [.null]]
  let tBagB : Rel := .read [N] none [[.int 1], [.int 2], [.int 2], [.null]]
  let tAgg : Rel := .read [N, R] none [
    [.int 1, .int 10],
    [.int 1, .int 20],
    [.int 2, .int 30],
    [.null, .int 40]
  ]
  let tEmpty : Rel := .read [R] none []
  let tSort : Rel := .read [N, R] none [
    [.int 2, .int 1],
    [.null, .int 2],
    [.int 1, .int 3],
    [.int 2, .int 4]
  ]
  [
    -- Kleene 3-valued logic filters
    evalCase "eval_filter_kleene_and" false
      (.filter t3vl (.and (.lit (.bool true) (.prim .boolean false)) (.field 1))),
    evalCase "eval_filter_kleene_or" false
      (.filter t3vl (.or (.lit (.bool true) (.prim .boolean false)) (.field 1))),
    evalCase "eval_filter_kleene_not" false
      (.filter t3vl (.not (.field 1))),
    evalCase "eval_filter_is_null" false
      (.filter t3vl (.isNull (.field 1))),
    -- Project + Emit
    evalCase "eval_project_emit" false
      (.project tLeft [.eq (.field 0) (.lit (.int 1) R)] (some [2, 1])),
    -- Cross
    evalCase "eval_cross" false
      (.cross (.read [R] none [[.int 1], [.int 2]]) (.read [S] none [[.str "a"], [.str "b"]])),
    evalCase "eval_cross_empty" false
      (.cross tLeft tEmpty),
    -- Joins (inner, left, right, full outer, semi, anti, single, mark)
    evalCase "eval_join_inner" false
      (.join tLeft tRight (.eq (.field 0) (.field 2)) none .inner),
    evalCase "eval_join_left" false
      (.join tLeft tRight (.eq (.field 0) (.field 2)) none .left),
    evalCase "eval_join_right" false
      (.join tLeft tRight (.eq (.field 0) (.field 2)) none .right),
    evalCase "eval_join_outer" false
      (.join tLeft tRight (.eq (.field 0) (.field 2)) none .outer),
    evalCase "eval_join_left_semi" false
      (.join tLeft tRight (.eq (.field 0) (.field 2)) none .leftSemi),
    evalCase "eval_join_left_anti" false
      (.join tLeft tRight (.eq (.field 0) (.field 2)) none .leftAnti),
    evalCase "eval_join_left_anti_nulls" false
      (.join tLeftNull tRightNull (.eq (.field 0) (.field 1)) none .leftAnti),
    evalCase "eval_join_left_mark_nulls" false
      (.join tLeftNull tRightNull (.eq (.field 0) (.field 1)) none .leftMark),
    evalCase "eval_join_left_post_filter" false
      (.join tLeft tRight (.eq (.field 0) (.field 2)) (some (.isNull (.field 3))) .left),
    -- Set operations (all 8)
    evalCase "eval_set_union_all" false (.set .unionAll tBagA [tBagB]),
    evalCase "eval_set_union_distinct" false (.set .unionDistinct tBagA [tBagB]),
    evalCase "eval_set_intersection_primary" false (.set .intersectionPrimary tBagA [tBagB]),
    evalCase "eval_set_intersection_multiset" false (.set .intersectionMultiset tBagA [tBagB]),
    evalCase "eval_set_intersection_multiset_all" false (.set .intersectionMultisetAll tBagA [tBagB]),
    evalCase "eval_set_minus_primary" false (.set .minusPrimary tBagA [tBagB]),
    evalCase "eval_set_minus_primary_all" false (.set .minusPrimaryAll tBagA [tBagB]),
    evalCase "eval_set_minus_multiset" false (.set .minusMultiset tBagA [tBagB]),
    -- Sort & Fetch
    evalCase "eval_sort_asc_nulls_first" true
      (.sort tSort [⟨.field 0, .ascNullsFirst⟩, ⟨.field 1, .ascNullsLast⟩]),
    evalCase "eval_sort_desc_nulls_last" true
      (.sort tSort [⟨.field 0, .descNullsLast⟩, ⟨.field 1, .ascNullsLast⟩]),
    evalCase "eval_fetch_slice" true
      (.fetch (.sort tSort [⟨.field 1, .ascNullsLast⟩]) 1 (some 2)),
    -- Aggregates
    evalCase "eval_agg_group_by_nulls" false
      (.aggregate tAgg [.field 0] [[0]] [.countStar, .sum (.field 1), .min (.field 1), .max (.field 1)]),
    evalCase "eval_agg_global_empty" false
      (.aggregate tEmpty [] [] [.countStar, .sum (.field 0)]),
    evalCase "eval_agg_rollup" false
      (.aggregate tAgg [.field 0] [[0], []] [.countStar, .sum (.field 1)]),
    -- Window
    evalCase "eval_window_rows_sum_and_rn" false
      (.window tAgg
        [⟨.aggregate (.sum (.field 1)), .rows, .unbounded, .currentRow⟩,
         ⟨.rowNumber, .rows, .unbounded, .unbounded⟩]
        [.field 0] [⟨.field 1, .ascNullsLast⟩])
  ]

def decimalCases : List Json := [
  decBinCase "add" ⟨1, 0⟩ ⟨1, 0⟩ (addTy ⟨1, 0⟩ ⟨1, 0⟩),
  decBinCase "add" ⟨38, 0⟩ ⟨38, 6⟩ (addTy ⟨38, 0⟩ ⟨38, 6⟩),
  decBinCase "subtract" ⟨10, 2⟩ ⟨15, 5⟩ (subTy ⟨10, 2⟩ ⟨15, 5⟩),
  decBinCase "multiply" ⟨19, 10⟩ ⟨19, 10⟩ (mulTy ⟨19, 10⟩ ⟨19, 10⟩),
  decBinCase "multiply" ⟨38, 38⟩ ⟨38, 38⟩ (mulTy ⟨38, 38⟩ ⟨38, 38⟩),
  decBinCase "divide" ⟨10, 2⟩ ⟨5, 1⟩ (divTy ⟨10, 2⟩ ⟨5, 1⟩),
  decBinCase "divide" ⟨33, 0⟩ ⟨1, 0⟩ (divTy ⟨33, 0⟩ ⟨1, 0⟩),
  decBinCase "divide" ⟨1, 0⟩ ⟨38, 38⟩ (divTy ⟨1, 0⟩ ⟨38, 38⟩),
  decBinCase "modulus" ⟨1, 1⟩ ⟨1, 0⟩ (modTy ⟨1, 1⟩ ⟨1, 0⟩),
  decBinCase "modulus" ⟨38, 38⟩ ⟨38, 0⟩ (modTy ⟨38, 38⟩ ⟨38, 0⟩),
  decUnaryCase "ceil" ⟨3, 2⟩ (ceilTy ⟨3, 2⟩),
  decUnaryCase "ceil" ⟨38, 0⟩ (ceilTy ⟨38, 0⟩),
  decUnaryCase "floor" ⟨38, 1⟩ (floorTy ⟨38, 1⟩),
  decUnaryCase "round" ⟨5, 2⟩ (roundTy ⟨5, 2⟩),
  decUnaryCase "round" ⟨38, 0⟩ (roundTy ⟨38, 0⟩)
]

/-! ## Deterministic seeded fuzzer -/

abbrev RngM := StateM UInt64

def nextU64 : RngM UInt64 := do
  let s ← get
  let s' := s * 6364136223846793005 + 1442695040888963407
  set s'
  return s'

local instance : Inhabited Ty := ⟨.prim .i64 false⟩
local instance : Inhabited JoinType := ⟨.inner⟩
local instance : Inhabited SetOp := ⟨.unionAll⟩
local instance : Inhabited SortDirection := ⟨.ascNullsLast⟩
local instance : Inhabited Rel := ⟨.read [] none []⟩

def randNat (bound : Nat) : RngM Nat := do
  if bound == 0 then return 0
  let v ← nextU64
  return (v.toNat / 65536) % bound

def randBool : RngM Bool := do return (← randNat 2) == 0

def randTy : RngM Ty := do
  let n ← randBool
  match ← randNat 7 with
  | 0 => return .prim .i64 n
  | 1 => return .prim .i32 n
  | 2 => return .prim .boolean n
  | 3 => return .prim .string n
  | 4 => return .prim .date n
  | 5 =>
      let p := (← randNat 38) + 1
      let sc ← randNat (p + 1)
      return .prim (.decimal p sc) n
  | _ =>
      let l := (← randNat 64) + 1
      return .prim (.varchar l) n

def randSchema : RngM Schema := do
  let k := (← randNat 4) + 1
  let mut s : Schema := []
  for _ in [:k] do
    s := s ++ [← randTy]
  return s

def randEmit (w : Nat) : RngM Emit := do
  if w == 0 || (← randNat 3) != 0 then return none
  let outLen := (← randNat (min w 4)) + 1
  let mut m : List Nat := []
  for _ in [:outLen] do
    m := m ++ [← randNat w]
  return some m

def randPred (s : Schema) : RngM Expr := do
  if s.isEmpty then return Expr.trueLit
  let i ← randNat s.length
  let j ← randNat s.length
  match ← randNat 5 with
  | 0 => return .isNull (.field i)
  | 1 => return .not (.isNull (.field i))
  | 2 =>
      let t1 := s[i]!
      let t2 := s[j]!
      if t1.sameKind t2 then return .eq (.field i) (.field j)
      else return .eq (.field i) (.field i)
  | 3 =>
      match s[i]! with
      | .prim p _ =>
          if p.intBacked then return .lt (.field i) (.field i)
          else return .isNull (.field i)
      | _ => return .isNull (.field i)
  | _ =>
      let a := Expr.isNull (.field i)
      let b := Expr.eq (.field j) (.field j)
      if ← randBool then return .and a b else return .or a b

def randExpr (s : Schema) : RngM Expr := do
  if s.isEmpty then return Expr.trueLit
  match ← randNat 4 with
  | 0 => return .field (← randNat s.length)
  | 1 => randPred s
  | 2 => return .lit (.int ((← randNat 100 : Nat) : Int)) (.prim .i64 (← randBool))
  | _ => return .lit (.bool (← randBool)) (.prim .boolean (← randBool))

def allJoinTypes : Array JoinType := #[
  .inner, .outer, .left, .right, .leftSemi, .rightSemi,
  .leftAnti, .rightAnti, .leftSingle, .rightSingle, .leftMark, .rightMark]

def allSetOps : Array SetOp := #[
  .minusPrimary, .minusPrimaryAll, .minusMultiset,
  .intersectionPrimary, .intersectionMultiset, .intersectionMultisetAll,
  .unionDistinct, .unionAll]

def allSortDirs : Array SortDirection := #[
  .ascNullsFirst, .ascNullsLast, .descNullsFirst, .descNullsLast]

def randI64Idx (s : Schema) : Option Nat :=
  let rec go (i : Nat) : Schema → Option Nat
    | [] => none
    | .prim .i64 _ :: _ => some i
    | _ :: rest => go (i + 1) rest
  go 0 s

def randMeasure (s : Schema) : RngM Measure := do
  match ← randNat 5, randI64Idx s with
  | 0, _ => return .countStar
  | 1, _ =>
      if s.isEmpty then return .countStar
      else return .count (.field (← randNat s.length))
  | 2, some idx => return .min (.field idx)
  | 3, some idx => return .max (.field idx)
  | 4, some idx => return .sum (.field idx)
  | _, _ => return .countStar

def flipNulls (s : Schema) : RngM Schema := do
  let mut out : Schema := []
  for t in s do
    out := out ++ [t.withNullable (← randBool)]
  return out

partial def genRel (depth : Nat) : RngM Rel := do
  if depth == 0 then
    let s ← randSchema
    let flt ← if (← randNat 3) == 0 then some <$> randPred s else pure none
    let em ← randEmit s.length
    return .read s flt [] em
  match ← randNat 9 with
  | 0 => -- Filter
      let inp ← genRel (depth - 1)
      let s := inp.schema.getD []
      let c ← randPred s
      let em ← randEmit s.length
      return .filter inp c em
  | 1 => -- Project
      let inp ← genRel (depth - 1)
      let s := inp.schema.getD []
      let n := (← randNat 3) + 1
      let mut es : List Expr := []
      for _ in [:n] do es := es ++ [← randExpr s]
      let em ← randEmit (s.length + n)
      return .project inp es em
  | 2 => -- Cross
      let l ← genRel (depth - 1)
      let r ← genRel (depth - 1)
      let w := (l.schema.getD []).length + (r.schema.getD []).length
      let em ← randEmit w
      return .cross l r em
  | 3 => -- Join (all 12 types + optional postJoinFilter + optional emit)
      let l ← genRel (depth - 1)
      let r ← genRel (depth - 1)
      let ls := l.schema.getD []
      let rs := r.schema.getD []
      let jt := allJoinTypes[← randNat allJoinTypes.size]!
      let cond ← randPred (ls ++ rs)
      let outS := jt.outputSchema ls rs
      let post ← if (← randBool) then some <$> randPred outS else pure none
      let em ← randEmit outS.length
      return .join l r cond post jt em
  | 4 => -- Set (same-nullability or mixed-nullability)
      let s ← randSchema
      let op := allSetOps[← randNat allSetOps.size]!
      let mixed ← randBool
      let s2 ← if mixed then flipNulls s else pure s
      let s3 ← if mixed then flipNulls s else pure s
      let p := Rel.read s none []
      let sec := if ← randBool then [Rel.read s2 none []] else [Rel.read s2 none [], Rel.read s3 none []]
      let em ← randEmit s.length
      return .set op p sec em
  | 5 => -- Fetch
      let inp ← genRel (depth - 1)
      let s := inp.schema.getD []
      let off ← randNat 10
      let cnt ← if ← randBool then some <$> randNat 20 else pure none
      let em ← randEmit s.length
      return .fetch inp off cnt em
  | 6 => -- Sort
      let inp ← genRel (depth - 1)
      let s := inp.schema.getD []
      if s.isEmpty then return inp
      let k := (← randNat (min s.length 3)) + 1
      let mut sfs : List SortField := []
      for _ in [:k] do
        let i ← randNat s.length
        let d := allSortDirs[← randNat allSortDirs.size]!
        sfs := sfs ++ [⟨.field i, d⟩]
      let em ← randEmit s.length
      return .sort inp sfs em
  | 7 => -- Window
      let inp ← genRel (depth - 1)
      let s := inp.schema.getD []
      if s.isEmpty then return inp
      let sortIdx ← randNat s.length
      let dir := allSortDirs[← randNat allSortDirs.size]!
      let parts ← if ← randBool then pure [Expr.field (← randNat s.length)] else pure []
      let fn : WindowFn :=
        match ← randNat 4, randI64Idx s with
        | 0, _ => .rowNumber
        | 1, _ => .rank
        | 2, _ => .denseRank
        | _, some idx => .aggregate (.sum (.field idx))
        | _, none => .rowNumber
      let wf : WindowRelFunction := ⟨fn, .rows, .unbounded, .currentRow⟩
      let em ← randEmit (s.length + 1)
      return .window inp [wf] parts [⟨.field sortIdx, dir⟩] em
  | _ => -- Aggregate (with grouping sets, rollup, distinct, measures, emit)
      let inp ← genRel (depth - 1)
      let s := inp.schema.getD []
      let ng := min s.length (← randNat 4)
      let mut gexprs : List Expr := []
      for i in [:ng] do gexprs := gexprs ++ [.field i]
      let mut sets : List (List Nat) := []
      if ng == 0 then
        sets := []
      else
        match ← randNat 4 with
        | 0 => sets := [List.range ng] -- simple GROUP BY
        | 1 => -- ROLLUP
            for k in [:ng + 1] do
              sets := sets ++ [List.range (ng - k)]
        | 2 => -- reversed singletons
            sets := (List.range ng).reverse.map fun i => [i]
        | _ => -- overlapping sets covering every grouping expr
            sets := [List.range ng, [0]]
      let nm ← if ng == 0 then pure ((← randNat 2) + 1) else randNat 3
      let mut ms : List Measure := []
      for _ in [:nm] do ms := ms ++ [← randMeasure s]
      let outLen := ng + nm + (if 1 < sets.length then 1 else 0)
      let em ← randEmit outLen
      return .aggregate inp gexprs sets ms em

def genInvalidCase (idx : Nat) : RngM Json := do
  let s ← randSchema
  let base := Rel.read s none []
  match ← randNat 10 with
  | 0 => -- emit index out of bounds on Read/Project/Join
      let r : Rel :=
        match ← randNat 3 with
        | 0 => .read s none [] (some [s.length + 2])
        | 1 => .project base [.field 0] (some [s.length + 1])
        | _ => .join base (Rel.read [R] none []) Expr.trueLit none .leftSemi (some [s.length])
      return relCase s!"fuzz_{idx}_invalid_emit_oob" r
  | 1 => -- negative emit index (raw ProtoJSON since Lean Emit uses Nat)
      let relJson := Json.mkObj [("read", Json.mkObj [
        ("common", Json.mkObj [("emit", Json.mkObj [("outputMapping", Json.arr #[toJson (-1 : Int)])])]),
        ("baseSchema", Json.mkObj [
          ("names", Json.arr ((fieldNames (schemaNameCount s)).map toJson).toArray),
          ("struct", Json.mkObj [
            ("types", Json.arr (s.map tyToProtoJson).toArray),
            ("nullability", "NULLABILITY_REQUIRED")])]),
        ("namedTable", Json.mkObj [("names", Json.arr #["t"])])])]
      return rawInvalidCase s!"fuzz_{idx}_invalid_emit_neg" relJson
  | 2 => -- aggregate with unused grouping expression
      return relCase s!"fuzz_{idx}_invalid_agg_unused_gexpr"
        (.aggregate base [.field 0] [] [.countStar])
  | 3 => -- aggregate with out-of-range grouping reference
      return relCase s!"fuzz_{idx}_invalid_agg_ref_oob"
        (.aggregate base [.field 0] [[3]] [.countStar])
  | 4 => -- aggregate with zero output columns
      return relCase s!"fuzz_{idx}_invalid_agg_zero_cols"
        (.aggregate base [] [] [])
  | 5 => -- Filter or Project with out-of-bounds field reference
      let r : Rel :=
        if ← randBool then .filter base (.isNull (.field (s.length + 1)))
        else .project base [.field (s.length + 1)]
      return relCase s!"fuzz_{idx}_invalid_field_ref_oob" r
  | 6 => -- Join condition referencing out-of-bounds field
      let r2 := Rel.read [R] none []
      return relCase s!"fuzz_{idx}_invalid_join_cond_oob"
        (.join base r2 (.isNull (.field (s.length + 2))) none .inner)
  | 7 => -- PostJoinFilter referencing right-side field on LEFT_SEMI (OOB for output schema)
      let r2 := Rel.read [R, S] none []
      return relCase s!"fuzz_{idx}_invalid_post_join_oob"
        (.join base r2 Expr.trueLit (some (.isNull (.field s.length))) .leftSemi)
  | 8 => -- SetRel with mismatched column counts
      let r2 := Rel.read (s ++ [R]) none []
      return relCase s!"fuzz_{idx}_invalid_set_arity"
        (.set .unionAll base [r2])
  | _ => -- SetRel with incompatible column types (i64 vs string)
      let r1 := Rel.read [R] none []
      let r2 := Rel.read [S] none []
      return relCase s!"fuzz_{idx}_invalid_set_type"
        (.set .unionAll r1 [r2])
def genDecimalCase : RngM Json := do
  let p1 := (← randNat 38) + 1
  let s1 ← randNat (p1 + 1)
  let p2 := (← randNat 38) + 1
  let s2 ← randNat (p2 + 1)
  let d1 : DecimalTy := ⟨p1, s1⟩
  let d2 : DecimalTy := ⟨p2, s2⟩
  match ← randNat 8 with
  | 0 => return decBinCase "add" d1 d2 (addTy d1 d2)
  | 1 => return decBinCase "subtract" d1 d2 (subTy d1 d2)
  | 2 => return decBinCase "multiply" d1 d2 (mulTy d1 d2)
  | 3 => return decBinCase "divide" d1 d2 (divTy d1 d2)
  | 4 => return decBinCase "modulus" d1 d2 (modTy d1 d2)
  | 5 => return decUnaryCase "ceil" d1 (ceilTy d1)
  | 6 => return decUnaryCase "floor" d1 (floorTy d1)
  | _ => return decUnaryCase "round" d1 (roundTy d1)

def generateFuzz (count : Nat) (seed : UInt64) : Json :=
  let (relCases, decCases) := (go count).run' seed
  Json.mkObj [
    ("source", s!"substrait-lean-fuzz(n={count},seed={seed})"),
    ("relationCases", Json.arr relCases.toArray),
    ("decimalCases", Json.arr decCases.toArray)]
where
  go (n : Nat) : RngM (List Json × List Json) := do
    let mut rcs : List Json := []
    let mut dcs : List Json := []
    for i in [:n] do
      if i % 5 == 4 then
        rcs := rcs ++ [← genInvalidCase i]
      else
        let depth := (← randNat 3) + 1
        let r ← genRel depth
        rcs := rcs ++ [relCase s!"fuzz_{i}_d{depth}" r]
      dcs := dcs ++ [← genDecimalCase]
    return (rcs, dcs)

end ExportCorpus

def parseArgs : List String → (Option Nat × UInt64)
  | [] => (none, 42)
  | "--fuzz" :: n :: rest =>
      let (_, seed) := parseArgs rest
      (n.toNat?, seed)
  | "--seed" :: s :: rest =>
      let (f, _) := parseArgs rest
      (f, s.toNat?.getD 42 |>.toUInt64)
  | _ :: rest => parseArgs rest

def main (args : List String) : IO Unit := do
  let (fuzzN, seed) := parseArgs args
  match fuzzN with
  | some n => IO.println (ExportCorpus.generateFuzz n seed).pretty
  | none =>
      let root := Json.mkObj [
        ("source", "substrait-lean"),
        ("relationCases", Json.arr (ExportCorpus.setCases ++ ExportCorpus.joinCases ++
          ExportCorpus.aggCases ++ ExportCorpus.emitAndWindowCases).toArray),
        ("decimalCases", Json.arr ExportCorpus.decimalCases.toArray),
        ("evalCases", Json.arr ExportCorpus.evalCases.toArray)]
      IO.println root.pretty
