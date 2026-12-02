-- SPDX-License-Identifier: Apache-2.0
/-!
# Types and values

A model of the Substrait type system (`site/docs/types/type_classes.md`).

Every type carries an outermost nullability flag. Compound types (`struct`,
`list`) carry nullability for themselves and for their children independently;
only the outermost flag is ever relaxed by relational operators.

Values are untyped; `Value.check v t` decides whether `v` is a member of the
type class `t` (including the range restrictions of the class).
-/

namespace Substrait

/-- Primitive (non-nested) type classes. -/
inductive Prim where
  | boolean
  | i8
  | i16
  | i32
  | i64
  | string
  /-- Days since `1970-01-01`. -/
  | date
  /-- `VARCHAR<L>`: at most `L` characters. -/
  | varchar (length : Nat)
  /-- `DECIMAL<P, S>`: the unscaled integer value, to be divided by `10^S`. -/
  | decimal (precision scale : Nat)
  deriving DecidableEq, Repr

/-- A Substrait data type. The `Bool` is the outermost nullability. -/
inductive Ty where
  | prim (p : Prim) (nullable : Bool)
  | struct (fields : List Ty) (nullable : Bool)
  | list (elem : Ty) (nullable : Bool)

/-- Runtime values. Integer-backed classes (`i8`..`i64`, `date`, `decimal`)
share the `int` constructor; `string` and `varchar` share `str`. -/
inductive Value where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | str (s : String)
  | struct (fields : List Value)
  | list (elems : List Value)

/-- A schema is the ordered list of field types of a relation's output. -/
abbrev Schema := List Ty

/-- A record: one value per field, positionally. -/
abbrev Row := List Value

/-! ## Decidable equality

Lean cannot derive `DecidableEq` for nested inductives, so we provide
structural Boolean equalities and prove them lawful. -/

mutual
def Ty.beq : Ty → Ty → Bool
  | .prim p n, .prim q m => p == q && n == m
  | .struct fs n, .struct gs m => Ty.beqList fs gs && n == m
  | .list e n, .list f m => Ty.beq e f && n == m
  | _, _ => false

def Ty.beqList : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => Ty.beq a b && Ty.beqList as bs
  | _, _ => false
end

mutual
theorem Ty.beq_iff : ∀ a b : Ty, Ty.beq a b = true ↔ a = b
  | .prim p n, b => by cases b <;> simp [Ty.beq]
  | .struct fs n, b => by cases b <;> simp [Ty.beq, Ty.beqList_iff fs]
  | .list e n, b => by cases b <;> simp [Ty.beq, Ty.beq_iff e]

theorem Ty.beqList_iff : ∀ as bs : List Ty, Ty.beqList as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [Ty.beqList]
  | a :: as, bs => by
      cases bs <;> simp [Ty.beqList, Ty.beq_iff a, Ty.beqList_iff as]
end

instance : DecidableEq Ty := fun a b => decidable_of_iff _ (Ty.beq_iff a b)

mutual
def Value.beq : Value → Value → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .struct as, .struct bs => Value.beqList as bs
  | .list as, .list bs => Value.beqList as bs
  | _, _ => false

def Value.beqList : List Value → List Value → Bool
  | [], [] => true
  | a :: as, b :: bs => Value.beq a b && Value.beqList as bs
  | _, _ => false
end

mutual
theorem Value.beq_iff : ∀ a b : Value, Value.beq a b = true ↔ a = b
  | .null, b => by cases b <;> simp [Value.beq]
  | .bool x, b => by cases b <;> simp [Value.beq]
  | .int x, b => by cases b <;> simp [Value.beq]
  | .str x, b => by cases b <;> simp [Value.beq]
  | .struct xs, b => by cases b <;> simp [Value.beq, Value.beqList_iff xs]
  | .list xs, b => by cases b <;> simp [Value.beq, Value.beqList_iff xs]

theorem Value.beqList_iff : ∀ as bs : List Value, Value.beqList as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [Value.beqList]
  | a :: as, bs => by
      cases bs <;> simp [Value.beqList, Value.beq_iff a, Value.beqList_iff as]
end

instance : DecidableEq Value := fun a b => decidable_of_iff _ (Value.beq_iff a b)

/-! ## Nullability -/

/-- The outermost nullability of a type. -/
def Ty.nullable : Ty → Bool
  | .prim _ n | .struct _ n | .list _ n => n

/-- Replace the outermost nullability of a type. -/
def Ty.withNullable : Ty → Bool → Ty
  | .prim p _, n => .prim p n
  | .struct fs _, n => .struct fs n
  | .list e _, n => .list e n

/-- Two types are compatible when they are identical except for the outermost
nullability (the rule used by set operations and `equal`). -/
def Ty.sameKind (a b : Ty) : Bool := a.withNullable false == b.withNullable false

/-- `boolean` with the given nullability. -/
abbrev boolTy (nullable : Bool) : Ty := .prim .boolean nullable

/-- Make every field of a schema nullable (outer join null-padding). -/
def Schema.nullable (s : Schema) : Schema := s.map (·.withNullable true)

/-- The per-field outermost nullability of a schema. -/
def Schema.nulls (s : Schema) : List Bool := s.map Ty.nullable

/-! ## Type classes as value sets -/

def Int.inBits (bits : Nat) (i : Int) : Bool :=
  -(2 ^ (bits - 1) : Int) ≤ i && i < (2 ^ (bits - 1) : Int)

/-- Range of `date`: `1000-01-01` to `9999-12-31`, as days since the epoch. -/
def dateMin : Int := -354285
def dateMax : Int := 2932896

/-- Largest `i64` (used for `count` results). -/
def i64Max : Int := 9223372036854775807

/-- Largest `i32` (used for the grouping-set index column). -/
def i32Max : Nat := 2147483647

/-- Whether a non-null value belongs to a primitive type class. -/
def Prim.admits : Prim → Value → Bool
  | .boolean, .bool _ => true
  | .i8, .int i => Int.inBits 8 i
  | .i16, .int i => Int.inBits 16 i
  | .i32, .int i => Int.inBits 32 i
  | .i64, .int i => Int.inBits 64 i
  | .date, .int i => dateMin ≤ i && i ≤ dateMax
  | .decimal p _, .int i => i.natAbs < 10 ^ p
  | .string, .str s => s.utf8ByteSize ≤ i32Max
  | .varchar l, .str s => s.length ≤ l
  | _, _ => false

/-- Parameter constraints of the compound type classes. -/
def Prim.wf : Prim → Bool
  | .varchar l => 1 ≤ l && l ≤ i32Max
  | .decimal p s => 1 ≤ p && p ≤ 38 && s ≤ p
  | _ => true

mutual
/-- Well-formed type: all type parameters are within the ranges the spec allows. -/
def Ty.wf : Ty → Bool
  | .prim p _ => p.wf
  | .struct fs _ => Ty.wfList fs
  | .list e _ => Ty.wf e

def Ty.wfList : List Ty → Bool
  | [] => true
  | t :: ts => Ty.wf t && Ty.wfList ts
end

mutual
/-- `check v t`: `v` is a value of type `t`. `null` inhabits exactly the
nullable types; nested values are checked against nested types. -/
def Value.check : Value → Ty → Bool
  | .null, t => t.nullable
  | .struct vs, .struct ts _ => Value.checkRow vs ts
  | .list vs, .list t _ => Value.checkAll vs t
  | v, .prim p _ => p.admits v
  | _, _ => false

/-- `checkRow r s`: the record `r` conforms to the schema `s`. -/
def Value.checkRow : List Value → List Ty → Bool
  | [], [] => true
  | v :: vs, t :: ts => Value.check v t && Value.checkRow vs ts
  | _, _ => false

def Value.checkAll : List Value → Ty → Bool
  | [], _ => true
  | v :: vs, t => Value.check v t && Value.checkAll vs t
end

/-- A row of `n` nulls (outer-join padding). -/
def nullRow (n : Nat) : Row := List.replicate n .null

end Substrait
