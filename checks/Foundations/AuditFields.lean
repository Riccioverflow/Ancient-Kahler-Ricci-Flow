import KRFFields
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.IsKahler.rotate_parallel,
    ``AncientKRF.swap_derivative,
    ``AncientKRF.ParallelField.complex_linear,
    ``AncientKRF.ParallelField.of_killing_pair,
    ``AncientKRF.EternalKappaSolution.preserve_isometry,
    ``AncientKRF.killing_of_flow_isometric,
    ``AncientKRF.EternalKappaSolution.killing_later,
    ``AncientKRF.EternalKappaSolution.parallel_later,
    ``AncientKRF.EternalKappaSolution.null_later,
    ``AncientKRF.constant_on_open,
    ``AncientKRF.ParallelOn.inner_eq,
    ``AncientKRF.ParallelOn.unique,
    ``AncientKRF.ParallelField.curvature,
    ``AncientKRF.ParallelField.ricci_null,
    ``AncientKRF.ParallelField.unique,
    ``AncientKRF.EternalKappaSolution.common_of_extension
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.EternalKappaSolution.common_of_extension
#print axioms AncientKRF.EternalKappaSolution.preserve_isometry
#print axioms AncientKRF.EternalKappaSolution.killing_later
#print axioms AncientKRF.EternalKappaSolution.parallel_later
#print axioms AncientKRF.ParallelField.of_killing_pair
#print axioms DifferentialGeometry.RicciFlow.pullbackMetricCross_eq_of_initial_isometry_of_complete_bounded_curvature
#print axioms DifferentialGeometry.Geometry.Connection.globalIntegralCurve_inner_eq_of_parallel_section
