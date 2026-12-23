import KRFParallel
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.LocalEquation.ball_control,
    ``AncientKRF.LocalEquation.bound_of_equation,
    ``AncientKRF.LocalEquation.smooth_of_equation,
    ``AncientKRF.Parallel.gamma_apply,
    ``AncientKRF.Parallel.gamma_correction,
    ``AncientKRF.Parallel.gamma_smooth,
    ``AncientKRF.Parallel.joint_of_compacts,
    ``AncientKRF.Parallel.gamma_limit,
    ``AncientKRF.Parallel.from_to,
    ``AncientKRF.Parallel.to_from,
    ``AncientKRF.Parallel.vector_at,
    ``AncientKRF.Parallel.vector_smooth_iff,
    ``AncientKRF.Parallel.matrix_at,
    ``AncientKRF.Parallel.matrix_vector,
    ``AncientKRF.Parallel.matrix_fixed,
    ``AncientKRF.Parallel.matrix_limit,
    ``AncientKRF.Parallel.vector_nabla,
    ``AncientKRF.Parallel.inverse_good,
    ``AncientKRF.Parallel.fixed_vector,
    ``AncientKRF.Parallel.fixed_smooth,
    ``AncientKRF.Parallel.matrix_product,
    ``AncientKRF.Eternal.diagonal_models,
    ``AncientKRF.Eternal.local_pullbacks,
    ``AncientKRF.Parallel.ParallelAt.matrix_smooth,
    ``AncientKRF.Parallel.ParallelAt.column,
    ``AncientKRF.Parallel.ParallelAt.equation,
    ``AncientKRF.Parallel.equation_on_chart,
    ``AncientKRF.Parallel.parallel_of_equation,
    ``AncientKRF.Parallel.extend_field,
    ``AncientKRF.Parallel.tangent_left,
    ``AncientKRF.Parallel.push_field,
    ``AncientKRF.Parallel.smooth_of_push,
    ``AncientKRF.Eternal.pulled_parallel,
    ``AncientKRF.Eternal.complex_parallel,
    ``AncientKRF.Eternal.kahler,
    ``AncientKRF.Eternal.simultaneous,
    ``AncientKRF.Eternal.joint_smooth,
    ``AncientKRF.Eternal.evolution,
    ``AncientKRF.Eternal.kappa,
    ``AncientKRF.Eternal.eternal_kappa,
    ``AncientKRF.Eternal.peak,
    ``AncientKRF.AncientFlow.KappaSolution.eternal_kahler_limit,
    ``AncientKRF.Parallel.natural,
    ``AncientKRF.Parallel.tendsto_operator,
    ``AncientKRF.Parallel.action_apply,
    ``AncientKRF.Parallel.action_smooth,
    ``AncientKRF.Parallel.action_limit,
    ``AncientKRF.Parallel.parallel_limit,
    ``AncientKRF.Parallel.parallel_pullback,
    ``AncientKRF.Parallel.smooth_matrix_limit,
    ``AncientKRF.Parallel.stable,
    ``AncientKRF.Models.reindex,
    ``DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.slice_models
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.AncientFlow.KappaSolution.eternal_kahler_limit
#print axioms AncientKRF.Eternal.kahler
#print axioms AncientKRF.Eternal.kappa
#print axioms AncientKRF.Eternal.simultaneous
#print axioms AncientKRF.Eternal.local_pullbacks
#print axioms AncientKRF.Parallel.stable
#print axioms AncientKRF.Parallel.parallel_pullback
#print axioms AncientKRF.LocalEquation.smooth_limit
#print axioms DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.covDerivAlong_map_of_local_isometry_on_of_mdifferentiableAt
#print axioms DifferentialGeometry.Geometry.Comparison.Variation.Covariant.covDerivAlong_restrict_eq_leviCivita
#print axioms DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.mapCPConvergence_chartGramOnE_of_metricCP
#print axioms DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.mapCInfConvergence_chartChristoffel_of_gram
#print axioms DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.canonicalSeed
