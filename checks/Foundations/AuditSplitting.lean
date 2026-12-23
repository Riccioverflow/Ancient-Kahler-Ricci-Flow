import KRFSplitting
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.RicciGauge.cov_smooth,
    ``AncientKRF.RicciGauge.pulled_smooth_slice,
    ``AncientKRF.RicciGauge.rank_and_invariance,
    ``AncientKRF.ricciSharp_null,
    ``AncientKRF.IsKahler.sharp_null_iff,
    ``AncientKRF.IsKahler.parallel_kernel_of_invariant,
    ``AncientKRF.EternalKappaSolution.ricci_rank,
    ``AncientKRF.inner_ext_at,
    ``AncientKRF.IsKahler.ricci_commutes,
    ``AncientKRF.IsKahler.ricci_eigenframe,
    ``AncientKRF.ricciEnd_eq_raised,
    ``AncientKRF.ricciQuadAt_eq,
    ``AncientKRF.quad_eigen,
    ``AncientKRF.geometric_reaction,
    ``AncientKRF.RicciGauge.apply_pulled,
    ``AncientKRF.RicciGauge.inner_pulled,
    ``AncientKRF.RicciGauge.rank_pulled,
    ``AncientKRF.RicciGauge.pulled_symm,
    ``AncientKRF.RicciGauge.pulled_nonneg,
    ``AncientKRF.RicciGauge.commutes,
    ``AncientKRF.RicciGauge.pulled_deriv,
    ``AncientKRF.RankMP.from_forms,
    ``AncientKRF.exists_ricciGauge,
    ``AncientKRF.RicciGauge.form_eval,
    ``AncientKRF.RicciGauge.form_laplacian,
    ``AncientKRF.RicciGauge.form_heat,
    ``AncientKRF.RicciGauge.form_inequality,
    ``AncientKRF.RankMP.PositiveHeat.parallel_kernel,
    ``AncientKRF.Lowering.lower_eval,
    ``AncientKRF.Lowering.smooth_lower,
    ``AncientKRF.Lowering.lower_derivative,
    ``AncientKRF.Lowering.lower_laplacian,
    ``AncientKRF.Moving.diff_apply,
    ``AncientKRF.Moving.deriv_of_apply,
    ``AncientKRF.Moving.pair_deriv,
    ``AncientKRF.KahlerIdentities.smul_second,
    ``AncientKRF.KahlerIdentities.bisec_smul,
    ``AncientKRF.KahlerIdentities.bisec_cauchy,
    ``AncientKRF.KahlerIdentities.bisec_null,
    ``AncientKRF.KahlerIdentities.null_of_basis,
    ``AncientKRF.KahlerIdentities.null_curvature,
    ``AncientKRF.sharp_eq_raised,
    ``AncientKRF.ricci_fixed_deriv,
    ``AncientKRF.ricci_moving_deriv,
    ``AncientKRF.RankMP.from_pairings,
    ``AncientKRF.RankMP.PositiveHeat.interval,
    ``AncientKRF.RankMP.PositiveHeat.translate,
    ``AncientKRF.RankMP.PositiveHeat.rank_le,
    ``AncientKRF.RankMP.PositiveHeat.left_interval,
    ``AncientKRF.contraction_in_eigenframe,
    ``AncientKRF.IsKahler.contraction_bisec,
    ``AncientKRF.IsKahler.bisec_sum,
    ``AncientKRF.IsKahler.contraction_bounds,
    ``AncientKRF.IsKahler.contraction_on_kernel,
    ``AncientKRF.IsKahler.contraction_symm,
    ``AncientKRF.paperRm_smul,
    ``AncientKRF.IsKahler.ricci_trace,
    ``AncientKRF.IsKahler.ricci_J_diag,
    ``AncientKRF.IsKahler.ricci_J,
    ``AncientKRF.IsKahler.ricci_cauchy,
    ``AncientKRF.IsKahler.ricci_kernel,
    ``AncientKRF.IsKahler.ricci_null_iff,
    ``AncientKRF.PeakFlow.rank_pos,
    ``AncientKRF.PeakFlow.slice_ranks,
    ``AncientKRF.AncientFlow.KappaSolution.peak_ricci_rank,
    ``AncientKRF.RicciGauge.smooth_slice,
    ``AncientKRF.RicciGauge.smooth_slice_inv,
    ``AncientKRF.RicciGauge.pulled_smooth,
    ``AncientKRF.second_ricci_eq,
    ``AncientKRF.lapRic_rough,
    ``AncientKRF.PeakFlow.normalized_heat,
    ``AncientKRF.AncientFlow.KappaSolution.peak_ricci_heat,
    ``AncientKRF.RicciGauge.push_kernel,
    ``AncientKRF.RicciGauge.kernel_invariant,
    ``AncientKRF.Moving.diff_pairings,
    ``AncientKRF.Moving.operator_deriv
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.AncientFlow.KappaSolution.peak_ricci_heat
#print axioms AncientKRF.IsKahler.ricci_null_iff
#print axioms AncientKRF.IsKahler.contraction_bounds
#print axioms AncientKRF.geometric_reaction
#print axioms AncientKRF.ricci_moving_deriv
#print axioms AncientKRF.exists_ricciGauge
#print axioms AncientKRF.RicciGauge.commutes
#print axioms AncientKRF.RicciGauge.form_heat
#print axioms AncientKRF.RicciGauge.form_inequality
#print axioms DifferentialGeometry.RicciFlow.ricciPairDeriv
#print axioms DifferentialGeometry.RicciFlow.exists_uhlenbeck_isometry_on_interval
#print axioms DifferentialGeometry.RicciFlow.ricci_ode_unique_on_interval
#print axioms DifferentialGeometry.Geometry.Curvature.rawBundleConnLap_pullback_metricRicci_eq_roughLap0STensor
#print axioms AncientKRF.AncientFlow.KappaSolution.peak_ricci_rank
#print axioms AncientKRF.EternalKappaSolution.ricci_rank
#print axioms AncientKRF.RicciGauge.rank_and_invariance
#print axioms AncientKRF.RankMP.PositiveHeat.parallel_kernel
#print axioms PositiveSystem.finrank_range_spatially_constant_and_locally_constant_of_contMDiffOn
#print axioms PositiveSystem.exists_parallel_kernel_at_right_endpoint_of_constant_rank
