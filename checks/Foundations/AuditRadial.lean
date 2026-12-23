import KRFRadial
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Radial.dual_eval,
    ``AncientKRF.Radial.exterior_killing,
    ``AncientKRF.Radial.exterior_angular,
    ``AncientKRF.Radial.no_chart,
    ``AncientKRF.Radial.chart_failure,
    ``AncientKRF.Radial.potential_lower,
    ``AncientKRF.Radial.lift,
    ``AncientKRF.Radial.smooth,
    ``AncientKRF.Radial.model_d,
    ``AncientKRF.Radial.rep_eval,
    ``AncientKRF.Radial.ricci_diag,
    ``AncientKRF.Radial.obstruction,
    ``AncientKRF.Radial.no_return,
    ``AncientKRF.Radial.value,
    ``AncientKRF.Radial.regular,
    ``AncientKRF.Radial.skew
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Radial.potential_lower
#print axioms AncientKRF.Radial.skew
#print axioms AncientKRF.Radial.no_return
#print axioms AncientKRF.Radial.lift
#print axioms AncientKRF.Radial.no_chart
#print axioms AncientKRF.Radial.ricci_diag
#print axioms AncientKRF.Radial.exterior_angular
#print axioms AncientKRF.Radial.obstruction
#print axioms AncientKRF.Radial.chart_failure
