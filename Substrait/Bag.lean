-- SPDX-License-Identifier: Apache-2.0
/-!
# Bag (multiset) helpers

Relations evaluate to lists of records. Most operators are specified up to
multiset equality; these helpers implement the multiset operations used by
`SetRel`. Their counting laws are proven in `SubstraitProofs.SetOps`.
-/

namespace Substrait

variable {α : Type} [BEq α] [LawfulBEq α]

/-- Remove duplicates, keeping the first occurrence of each element. -/
def dedupFrom (seen : List α) : List α → List α
  | [] => []
  | x :: xs => if x ∈ seen then dedupFrom seen xs else x :: dedupFrom (x :: seen) xs

def dedup (l : List α) : List α := dedupFrom [] l

/-- Multiset intersection: `count x (bagInter p s) = min (count x p) (count x s)`. -/
def bagInter : List α → List α → List α
  | [], _ => []
  | x :: xs, s => if x ∈ s then x :: bagInter xs (s.erase x) else bagInter xs s

/-- Multiset difference: `count x (bagDiff p s) = count x p - count x s`. -/
def bagDiff (p s : List α) : List α := s.foldl List.erase p

end Substrait
