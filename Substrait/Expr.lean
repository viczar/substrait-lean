-- SPDX-License-Identifier: Apache-2.0
import Substrait.Types

/-!
# Scalar expressions

A small fragment of Substrait scalar expressions: literals, direct field
references, the Kleene-logic boolean functions of `functions_boolean.yaml`,
and `equal` / `lt` / `is_null` from `functions_comparison.yaml`.

Nullability follows the function's nullability handling
(`site/docs/expressions/scalar_functions.md`): `and`, `or`, `not`, `equal`
and `lt` are `MIRROR`; `is_null` is `DECLARED_OUTPUT` (always `boolean`).

`typeOf` returns `none` for ill-typed expressions. `eval` returns `none` when
evaluation fails (only possible for ill-typed expressions, see
`SubstraitProofs.Expr.eval_sound`).
-/

namespace Substrait

inductive Expr where
  /-- A literal with its declared type. -/
  | lit (v : Value) (t : Ty)
  /-- `FieldReference` to a top-level field of the input record. -/
  | field (index : Nat)
  | and (a b : Expr)
  | or (a b : Expr)
  | not (a : Expr)
  | eq (a b : Expr)
  | lt (a b : Expr)
  | isNull (a : Expr)

/-- Integer-backed types, compared with `lt`. -/
def Prim.intBacked : Prim → Bool
  | .i8 | .i16 | .i32 | .i64 | .date | .decimal .. => true
  | _ => false

/-- The integer types `i8`..`i64`. -/
def Prim.isInt : Prim → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | _ => false

namespace Expr

def typeOf (s : Schema) : Expr → Option Ty
  | .lit v t => if t.wf && v.check t then some t else none
  | .field i => s[i]?
  | .and a b | .or a b =>
      match a.typeOf s, b.typeOf s with
      | some (.prim .boolean na), some (.prim .boolean nb) => some (boolTy (na || nb))
      | _, _ => none
  | .not a =>
      match a.typeOf s with
      | some (.prim .boolean n) => some (boolTy n)
      | _ => none
  | .eq a b =>
      match a.typeOf s, b.typeOf s with
      | some ta, some tb =>
          if ta.sameKind tb then some (boolTy (ta.nullable || tb.nullable)) else none
      | _, _ => none
  | .lt a b =>
      match a.typeOf s, b.typeOf s with
      | some (.prim p na), some (.prim q nb) =>
          if p = q && p.intBacked then some (boolTy (na || nb)) else none
      | _, _ => none
  | .isNull a =>
      match a.typeOf s with
      | some _ => some (boolTy false)
      | none => none

/-- `e` is a boolean-typed expression over `s` (filter / join conditions). -/
def isPredicate (s : Schema) (e : Expr) : Bool :=
  match e.typeOf s with
  | some (.prim .boolean _) => true
  | _ => false

end Expr

/-- Kleene `and`. -/
def kleeneAnd : Value → Value → Option Value
  | .bool a, .bool b => some (.bool (a && b))
  | .bool false, .null | .null, .bool false => some (.bool false)
  | .bool true, .null | .null, .bool true | .null, .null => some .null
  | _, _ => none

/-- Kleene `or`. -/
def kleeneOr : Value → Value → Option Value
  | .bool a, .bool b => some (.bool (a || b))
  | .bool true, .null | .null, .bool true => some (.bool true)
  | .bool false, .null | .null, .bool false | .null, .null => some .null
  | _, _ => none

def kleeneNot : Value → Option Value
  | .bool a => some (.bool !a)
  | .null => some .null
  | _ => none

/-- `equal`: `null` if either side is `null`. -/
def nullableEq : Value → Value → Value
  | .null, _ | _, .null => .null
  | a, b => .bool (decide (a = b))

/-- `lt` on integer-backed values: `null` if either side is `null`. -/
def nullableLt : Value → Value → Option Value
  | .int a, .int b => some (.bool (decide (a < b)))
  | .null, .int _ | .int _, .null | .null, .null => some .null
  | _, _ => none

namespace Expr

def eval (row : Row) : Expr → Option Value
  | .lit v _ => some v
  | .field i => row[i]?
  | .and a b =>
      match a.eval row, b.eval row with
      | some x, some y => kleeneAnd x y
      | _, _ => none
  | .or a b =>
      match a.eval row, b.eval row with
      | some x, some y => kleeneOr x y
      | _, _ => none
  | .not a =>
      match a.eval row with
      | some x => kleeneNot x
      | none => none
  | .eq a b =>
      match a.eval row, b.eval row with
      | some x, some y => some (nullableEq x y)
      | _, _ => none
  | .lt a b =>
      match a.eval row, b.eval row with
      | some x, some y => nullableLt x y
      | _, _ => none
  | .isNull a =>
      match a.eval row with
      | some x => some (.bool (decide (x = .null)))
      | none => none

/-- Every field reference in `e` is below `n`. -/
def refsBelow (n : Nat) : Expr → Bool
  | .lit .. => true
  | .field i => decide (i < n)
  | .and a b | .or a b | .eq a b | .lt a b => a.refsBelow n && b.refsBelow n
  | .not a | .isNull a => a.refsBelow n

end Expr

/-- The literal `true` (the default join condition). -/
def Expr.trueLit : Expr := .lit (.bool true) (boolTy false)

end Substrait
