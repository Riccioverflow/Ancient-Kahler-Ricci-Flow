import KRFSlope
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Slope.ric_deriv,
    ``AncientKRF.Slope.ric_speed,
    ``AncientKRF.Slope.growth,
    ``AncientKRF.Slope.half,
    ``AncientKRF.Slope.slope,
    ``AncientKRF.Infinity.degenerates,
    ``AncientKRF.Infinity.scaled_degenerates,
    ``AncientKRF.Slope.segment,
    ``AncientKRF.Slope.test,
    ``AncientKRF.Slope.uniform_rm,
    ``AncientKRF.Slope.uniform_ric
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Slope.uniform_ric
#print axioms AncientKRF.Slope.growth
#print axioms AncientKRF.Infinity.scaled_degenerates
