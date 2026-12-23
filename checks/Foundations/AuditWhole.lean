import KRFWhole
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Whole.infinite_radius,
    ``AncientKRF.Whole.injective,
    ``AncientKRF.Whole.curvature_zero,
    ``AncientKRF.Whole.tangent_model,
    ``AncientKRF.Whole.ricci_zero,
    ``AncientKRF.AncientFlow.KappaSolution.static,
    ``AncientKRF.Whole.euclidean_model,
    ``AncientKRF.Whole.velocity,
    ``AncientKRF.Whole.constant_structure,
    ``AncientKRF.Whole.complex_norm,
    ``AncientKRF.Whole.complex_coordinates,
    ``AncientKRF.Whole.point,
    ``AncientKRF.Whole.point_model,
    ``AncientKRF.Whole.standard,
    ``AncientKRF.AncientFlow.KappaSolution.flat_model,
    ``AncientKRF.AncientFlow.KappaSolution.flat_or_positive
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.AncientFlow.KappaSolution.flat_model
#print axioms AncientKRF.AncientFlow.KappaSolution.flat_or_positive
#print axioms AncientKRF.AncientFlow.KappaSolution.static
#print axioms AncientKRF.Whole.infinite_radius
#print axioms AncientKRF.Whole.tangent_model
#print axioms AncientKRF.Whole.euclidean_model
#print axioms AncientKRF.Whole.constant_structure
#print axioms AncientKRF.Whole.complex_coordinates
#print axioms AncientKRF.Whole.standard
