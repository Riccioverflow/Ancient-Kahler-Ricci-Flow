import KRFDilation
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.rmNorm_scale,
    ``AncientKRF.AncientFlow.dilate_metric,
    ``AncientKRF.AncientFlow.dilate_norm,
    ``AncientKRF.AncientFlow.dilate_scalar,
    ``AncientKRF.AncientFlow.dilate_solution,
    ``AncientKRF.AncientFlow.dilate_typeI,
    ``AncientKRF.Backward.Train.past,
    ``AncientKRF.Backward.Train.nc,
    ``AncientKRF.Backward.Train.kahler,
    ``AncientKRF.Backward.Train.bk,
    ``AncientKRF.Backward.Train.scalar,
    ``AncientKRF.Backward.Train.complete_metric,
    ``AncientKRF.Backward.Train.complete,
    ``AncientKRF.Backward.Train.bounded,
    ``AncientKRF.Backward.Train.inj,
    ``AncientKRF.Backward.Train.compact,
    ``AncientKRF.Backward.Train.limit_at_mark,
    ``AncientKRF.Backward.Train.limit_bounds
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.rmNorm_scale
#print axioms AncientKRF.AncientFlow.dilate_typeI
#print axioms AncientKRF.Backward.Train.inj
#print axioms AncientKRF.Backward.Train.compact
#print axioms AncientKRF.Backward.Train.limit_at_mark
#print axioms AncientKRF.Backward.Train.limit_bounds
