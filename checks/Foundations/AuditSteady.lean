import KRFSteady
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Harnack.Steady.local_bound,
    ``AncientKRF.AncientFlow.KappaSolution.peak_steady,
    ``AncientKRF.Harnack.Steady.gain,
    ``AncientKRF.Harnack.Steady.all_origins,
    ``AncientKRF.Harnack.Steady.cov,
    ``AncientKRF.Harnack.Steady.commute,
    ``AncientKRF.Harnack.Steady.rotated,
    ``AncientKRF.Harnack.Steady.hamilton,
    ``AncientKRF.Harnack.Steady.test_smooth,
    ``AncientKRF.Harnack.Steady.test_deriv,
    ``AncientKRF.Harnack.Steady.test_ricci,
    ``AncientKRF.Harnack.Steady.flat_deriv,
    ``AncientKRF.Harnack.Steady.primitive,
    ``AncientKRF.Harnack.Steady.reduce,
    ``AncientKRF.Harnack.Steady.solve,
    ``AncientKRF.Harnack.Steady.potential,
    ``AncientKRF.Harnack.Steady.hess_eq,
    ``AncientKRF.Harnack.Steady.directional_sq,
    ``AncientKRF.Harnack.Steady.square,
    ``AncientKRF.Harnack.Steady.heat_zero
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Harnack.Steady.local_bound
#print axioms AncientKRF.Harnack.Steady.gain
#print axioms AncientKRF.Harnack.Steady.cov
#print axioms AncientKRF.Harnack.Steady.primitive
#print axioms AncientKRF.Harnack.Steady.potential
#print axioms AncientKRF.Harnack.Steady.rotated
#print axioms AncientKRF.Harnack.Steady.hamilton
#print axioms AncientKRF.Harnack.Steady.reduce
#print axioms AncientKRF.AncientFlow.KappaSolution.peak_steady
#print axioms DifferentialGeometry.Geometry.gradientRicciSoliton_hamilton_constant
#print axioms DifferentialGeometry.DifferentialForm.exists_global_potential
