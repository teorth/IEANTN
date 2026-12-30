/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import Solution

open Lean Elab Command
set_option pp.all true
#check @Alpoge2026RH.v1.challenge_riemann_hypothesis
#print axioms Alpoge2026RH.v1.challenge_riemann_hypothesis

run_elab do
  let ci ← getConstInfo ``Alpoge2026RH.v1.challenge_riemann_hypothesis
  unless ci.isTheorem && ci.levelParams.isEmpty &&
      ci.type == mkConst ``Alpoge2026RH.v1.riemann_hypothesis do
    throwError "Solution is not the exact closed node conclusion"
  let conclusion ← getConstInfo ``Alpoge2026RH.v1.riemann_hypothesis
  match conclusion with
  | .defnInfo d =>
    unless d.value == mkConst ``RiemannHypothesis do
      throwError "Conclusion is not the existing Mathlib predicate"
  | _ => throwError "Conclusion is not a definition"
  let axioms ← Lean.collectAxioms ci.name
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.size == allowed.size && axioms.all allowed.contains do
    throwError "Unexpected transitive axiom set: {axioms}"
  for m in (← getEnv).header.modules do
    if m.module == `IEANTN.Nodes.Alpoge2026RH.v1.Challenge then
      throwError "Solution imported its Challenge"
  logInfo "RH_NODE_EXACT_TYPE_AND_AXIOMS_PASS"

example : RiemannHypothesis := Alpoge2026RH.v1.challenge_riemann_hypothesis
