import KRFRadius
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Radius.chart,
    ``AncientKRF.AncientFlow.KappaSolution.peak_at_infinity,
    ``AncientKRF.Radius.escape,
    ``AncientKRF.Radius.curvature_scale,
    ``AncientKRF.Radius.normal,
    ``AncientKRF.Radius.scale,
    ``AncientKRF.Radius.volume_scale
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Radius.normal
#print axioms AncientKRF.Radius.chart
#print axioms AncientKRF.Radius.escape
#print axioms AncientKRF.AncientFlow.KappaSolution.peak_at_infinity
