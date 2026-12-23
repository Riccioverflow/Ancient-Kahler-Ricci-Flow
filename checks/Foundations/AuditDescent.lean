import KRFDescent
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Descent.plane_pair,
    ``AncientKRF.Descent.plane_ricci,
    ``AncientKRF.Descent.plane_paper,
    ``AncientKRF.Descent.plane_scalar,
    ``AncientKRF.Descent.plane_norm,
    ``AncientKRF.Descent.bk_factor,
    ``AncientKRF.Splits.indices,
    ``AncientKRF.PeakFlow.reduction,
    ``AncientKRF.Descent.horizontal_ext,
    ``AncientKRF.Descent.flat_outer,
    ``AncientKRF.Descent.flat_inner,
    ``AncientKRF.Descent.complement,
    ``AncientKRF.Descent.restrict_complex,
    ``AncientKRF.Descent.kahler_factor,
    ``AncientKRF.Descent.metric_deriv,
    ``AncientKRF.Descent.slice_cov,
    ``AncientKRF.Descent.cross_apply,
    ``AncientKRF.Descent.cross_smooth,
    ``AncientKRF.Descent.kahler_cross,
    ``AncientKRF.Descent.paper_horizontal,
    ``AncientKRF.Descent.ricci_horizontal,
    ``AncientKRF.Descent.solution_factor,
    ``AncientKRF.Descent.joint_factor,
    ``AncientKRF.ScalarPeak.two,
    ``AncientKRF.Product.PlaneSplit.rotates,
    ``AncientKRF.Product.PlaneSplit.base_solution,
    ``AncientKRF.Product.PlaneSplit.scalar,
    ``AncientKRF.Product.PlaneSplit.base_peak,
    ``AncientKRF.Descent.operator,
    ``AncientKRF.Descent.ParallelOperator.projected,
    ``AncientKRF.AncientFlow.KappaSolution.peak_positive,
    ``AncientKRF.ScalarPeak.cross,
    ``AncientKRF.Descent.inclusion_smooth,
    ``AncientKRF.Descent.inclusion_deriv,
    ``AncientKRF.Descent.restriction_deriv,
    ``AncientKRF.Descent.horizontal_pair,
    ``AncientKRF.Descent.horizontal_cov,
    ``AncientKRF.Descent.bk_cross,
    ``AncientKRF.Descent.solution_cross
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.AncientFlow.KappaSolution.peak_positive
#print axioms AncientKRF.PeakFlow.reduction
#print axioms AncientKRF.Splits.indices
#print axioms AncientKRF.PeakFlow.euclidean
#print axioms AncientKRF.Product.PlaneSplit.lower
#print axioms AncientKRF.Product.PlaneSplit.base_peak
#print axioms AncientKRF.Product.PlaneSplit.base_solution
#print axioms AncientKRF.Descent.solution_factor
#print axioms AncientKRF.Descent.kahler_factor
#print axioms AncientKRF.Descent.bk_factor
#print axioms AncientKRF.Descent.slice_cov
#print axioms AncientKRF.Descent.kahler_cross
#print axioms AncientKRF.Descent.solution_cross
#print axioms DifferentialGeometry.Geometry.Connection.leviCivita_productVectorField_apply
#print axioms DifferentialGeometry.Geometry.Curvature.normSq0S_metricRm04At_productReal
#print axioms DifferentialGeometry.Geometry.Metric.Convergence.Naturality.ricciTensor_cross
