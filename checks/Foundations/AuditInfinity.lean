import KRFInfinity
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Infinity.Train.bound,
    ``AncientKRF.Infinity.Train.curvature,
    ``AncientKRF.Infinity.Train.window,
    ``AncientKRF.Infinity.radius_compare,
    ``AncientKRF.Infinity.limit_scalar,
    ``AncientKRF.Infinity.Train.inj,
    ``AncientKRF.Infinity.mapped,
    ``AncientKRF.Infinity.Selection.nearby,
    ``AncientKRF.Infinity.Train.solution,
    ``AncientKRF.Infinity.Train.complete,
    ``AncientKRF.Infinity.Train.bounded,
    ``AncientKRF.Infinity.tail_upper,
    ``AncientKRF.Infinity.select,
    ``AncientKRF.Infinity.shift_scalar,
    ``AncientKRF.Infinity.shift_equation,
    ``AncientKRF.Infinity.shift_smooth,
    ``AncientKRF.Infinity.thick,
    ``AncientKRF.Infinity.above,
    ``AncientKRF.Infinity.levels,
    ``AncientKRF.Infinity.Train.pos,
    ``AncientKRF.Infinity.Train.at_center,
    ``AncientKRF.Infinity.Train.control
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Infinity.select
#print axioms AncientKRF.Infinity.Train.control
#print axioms AncientKRF.Infinity.Train.window
#print axioms AncientKRF.Infinity.Train.inj
#print axioms AncientKRF.Infinity.mapped
#print axioms AncientKRF.Infinity.limit_scalar
