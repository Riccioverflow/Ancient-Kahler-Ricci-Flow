import KRFScaleLower
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.AncientFlow.forward_control,
    ``AncientKRF.AncientFlow.curvature_lower,
    ``AncientKRF.AncientFlow.KappaSolution.scalar_lower,
    ``AncientKRF.AncientFlow.KappaSolution.high_marks,
    ``AncientKRF.AncientFlow.KappaSolution.nonflat_blowdown,
    ``AncientKRF.AncientFlow.zoom_closed,
    ``AncientKRF.AncientFlow.zoom_rm,
    ``AncientKRF.rmNorm_square,
    ``AncientKRF.rmNorm_positive
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.AncientFlow.forward_control
#print axioms AncientKRF.AncientFlow.curvature_lower
#print axioms AncientKRF.AncientFlow.KappaSolution.scalar_lower
#print axioms AncientKRF.AncientFlow.KappaSolution.high_marks
#print axioms AncientKRF.AncientFlow.KappaSolution.nonflat_blowdown
