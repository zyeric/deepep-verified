import Lean

open Lean Elab Command in
/-- Reject any transitive proof axiom outside Lean's standard three. -/
elab "#assert_proof_axioms " id:ident : command => do
  let declaration ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axioms ← collectAxioms declaration
  let unexpected := axioms.filter fun axiomName =>
    axiomName != ``propext && axiomName != ``Classical.choice && axiomName != ``Quot.sound
  unless unexpected.isEmpty do
    throwErrorAt id "'{declaration}' depends on unapproved axioms: {unexpected.toList}"
