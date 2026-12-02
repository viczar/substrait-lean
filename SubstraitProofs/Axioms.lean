-- SPDX-License-Identifier: Apache-2.0
import Lean
import SubstraitProofs.Joins
import SubstraitProofs.Laws
import SubstraitProofs.Examples
import SubstraitProofs.Decimal
import SubstraitProofs.Extensions
import SubstraitProofs.Decomposable
import SubstraitProofs.Floats

/-!
# Axiom audit

Fails the build if any theorem in the `Substrait` namespace depends on an axiom
other than Lean's standard three — in particular on `sorryAx` (an unfinished
proof) or on `Lean.ofReduceBool` (`native_decide`, which trusts the compiler).
-/

open Lean Elab Command

elab "#assert_standard_axioms" : command => do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut checked := 0
  for (name, info) in (← getEnv).constants.toList do
    if (`Substrait).isPrefixOf name && info matches .thmInfo _ then
      checked := checked + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do bad := bad.push (name, ax)
  if checked == 0 then throwError "no theorems found in namespace `Substrait`"
  unless bad.isEmpty do throwError m!"theorems depend on non-standard axioms: {bad.toList}"

#assert_standard_axioms
