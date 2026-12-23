import KRFExperiment
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.KahlerIdentities.neg₁,
    ``AncientKRF.KahlerIdentities.neg₂,
    ``AncientKRF.KahlerIdentities.neg₃,
    ``AncientKRF.KahlerIdentities.neg₄,
    ``AncientKRF.KahlerIdentities.add₂,
    ``AncientKRF.KahlerIdentities.moveJ,
    ``AncientKRF.KahlerIdentities.moveJ_last,
    ``AncientKRF.KahlerIdentities.last_invariant,
    ``AncientKRF.KahlerIdentities.exchange,
    ``AncientKRF.KahlerIdentities.b_symm,
    ``AncientKRF.KahlerIdentities.b_J,
    ``AncientKRF.KahlerIdentities.b_J_right,
    ``AncientKRF.KahlerIdentities.b_sectional,
    ``AncientKRF.KahlerIdentities.b_add,
    ``AncientKRF.KahlerIdentities.b_sub,
    ``AncientKRF.KahlerIdentities.one_slot,
    ``AncientKRF.KahlerIdentities.polarization,
    ``AncientKRF.KahlerIdentities.component,
    ``AncientKRF.holVec_isHol,
    ``AncientKRF.IsHol.expand,
    ``AncientKRF.complex_bisection,
    ``AncientKRF.complexBK_iff,
    ``AncientKRF.AncientFlow.curvature,
    ``AncientKRF.AncientFlow.KappaSolution.curvature,
    ``AncientKRF.IsKahler.commute,
    ``AncientKRF.IsKahler.identities,
    ``AncientKRF.StripHarnack.ancient,
    ``AncientKRF.uniform_from_terminal,
    ``AncientKRF.DifferentialHarnack.integrate,
    ``AncientKRF.AncientFlow.kappa_of_terminal,
    ``AncientKRF.Plane.identities,
    ``AncientKRF.Plane.bisection,
    ``AncientKRF.Plane.sign_test,
    ``AncientKRF.Plane.scalar,
    ``AncientKRF.Plane.scalar_mixed,
    ``AncientKRF.Plane.norm_square,
    ``AncientKRF.Plane.attained,
    ``AncientKRF.Plane.check_bound,
    ``AncientKRF.scalar_scale,
    ``AncientKRF.scale_scalar_test,
    ``AncientKRF.scale_volume_test,
    ``AncientKRF.noncollapse_scale_iff,
    ``AncientKRF.mixedTrace_metric,
    ``AncientKRF.pointwise_of_identities,
    ``AncientKRF.pointwise_pinching,
    ``AncientKRF.pinching_complex_dim,
    ``AncientKRF.typeII_scalar,
    ``AncientKRF.two_sided_selection,
    ``AncientKRF.IsKahler.scale,
    ``AncientKRF.ricci_scale,
    ``AncientKRF.AncientFlow.zoom_scalar,
    ``AncientKRF.AncientFlow.zoom_equation,
    ``AncientKRF.BKAt.scale,
    ``AncientKRF.RoundTest.unit_geometry,
    ``AncientKRF.RoundTest.scaled_geometry,
    ``AncientKRF.RoundTest.scaled_round_test,
    ``AncientKRF.tolerance_pos,
    ``AncientKRF.tolerance_le_one,
    ``AncientKRF.tolerance_zero,
    ``AncientKRF.Blowups.curvature,
    ``AncientKRF.AncientFlow.KappaSolution.blowups,
    ``AncientKRF.Blowups.escape,
    ``AncientKRF.JointSmooth.restrict,
    ``AncientKRF.scale_fibers,
    ``AncientKRF.AncientFlow.zoom_smooth,
    ``AncientKRF.Plane.coord_turn,
    ``AncientKRF.Plane.transport_identities,
    ``AncientKRF.Plane.transport_sign,
    ``AncientKRF.surface_sign,
    ``AncientKRF.flat_complex_line,
    ``AncientKRF.surface_norm,
    ``AncientKRF.trace_bisections,
    ``AncientKRF.scalar_nonneg,
    ``AncientKRF.real_component_bound,
    ``AncientKRF.bound_of_squared,
    ``AncientKRF.frame_pinching,
    ``AncientKRF.scalar_le_norm,
    ``AncientKRF.unitaryValue_eq,
    ``AncientKRF.adapted_sum,
    ``AncientKRF.unitary_trace,
    ``AncientKRF.SliceNoncollapsed.volume,
    ``AncientKRF.NormalizedWindow.volume,
    ``AncientKRF.SliceNoncollapsed.exists_positive,
    ``AncientKRF.AncientFlow.KappaSolution.select,
    ``AncientKRF.AncientFlow.KappaSolution.window
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.pointwise_pinching
#print axioms AncientKRF.unitary_trace
#print axioms AncientKRF.noncollapse_scale_iff
#print axioms AncientKRF.AncientFlow.KappaSolution.window
#print axioms AncientKRF.SliceNoncollapsed.exists_positive
#print axioms AncientKRF.RoundTest.scaled_round_test
