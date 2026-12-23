import KRFDrop
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.EternalKappaSolution.cover_with_null,
    ``AncientKRF.LinearLimit.dominates,
    ``AncientKRF.AtInfinity.positive_near,
    ``AncientKRF.AtInfinity.null,
    ``AncientKRF.PeakFlow.new_null,
    ``AncientKRF.PeakFlow.drop,
    ``AncientKRF.AtInfinity.ricci_limit,
    ``AncientKRF.PeakFlow.impossible,
    ``AncientKRF.AncientFlow.KappaSolution.isTypeI,
    ``AncientKRF.AncientFlow.KappaSolution.typeI_bound
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.LinearLimit.dominates
#print axioms AncientKRF.AtInfinity.ricci_limit
#print axioms AncientKRF.AtInfinity.null
#print axioms AncientKRF.EternalKappaSolution.cover_with_null
#print axioms AncientKRF.PeakFlow.new_null
#print axioms AncientKRF.PeakFlow.drop
#print axioms AncientKRF.PeakFlow.impossible
#print axioms AncientKRF.AncientFlow.KappaSolution.isTypeI
#print axioms AncientKRF.AncientFlow.KappaSolution.typeI_bound
