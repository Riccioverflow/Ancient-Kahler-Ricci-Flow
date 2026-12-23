import KRFSpacetime.Result
import KRFSpacetime.Density
import KRFShrinker.Weak
import KRFShrinker.DensityLip
import KRFShrinker.Result
import KRFComplex.Result
import KRFFactor.Transport
import KRFFactor.Bishop
import KRFFactor.Result
import KRFIdentify.Result
import KRFIdentify.Small
import KRFSurface.Result
import KRFCover.Finite
import KRFCover.Descent
import KRFCover.Compact
import KRFSphere.Limits
import KRFSphere.Kernel
import KRFSphere.Plane
import KRFSphere.Positive
import KRFSphere.Piece
import KRFSphere.Four
import KRFRank.OperatorRank
import KRFRank.SectionFour
import KRFRank.RankFourAlternative
import KRFRank.MetricProduct
import KRFRank.RankFourPositive
import KRFRank.EinsteinFour
import KRFRank.IntrinsicSection
import KRFRank.VolumePolynomial
import KRFRank.HodgeSoliton
import KRFRank.VolumeGrowth
import KRFRank.HodgeRoots
import KRFRank.RankFourNormalized
import KRFRank.RankOscillation
import KRFRank.LocalCriterion
import KRFRank.SpeedCriterion
import KRFRank.SpeedCases
import KRFRank.TurnGap
import KRFRank.DefiniteEndpoints
import KRFRank.NoSeparated
import KRFRank.LowRank
import KRFRank.CompactReduction
import KRFRank.ParallelRepresentative
import KRFRank.MinimalSoliton
import KRFRank.ScalarOrthogonal
import KRFRank.SmallChartDerivative
import KRFRank.ScalarOrthogonalPoint
import KRFRank.MaximumTransport
import KRFRank.OneDerivative
import KRFRank.NonconstantObstruction
import KRFRank.AlgebraCriterion
import KRFRank.OperatorNormalizer
import KRFRank.ProlongRigidity
import KRFRank.NullPair
import KRFRank.PairTouchEstimate
import KRFRank.NullParallel
import KRFRank.DerivativeMember
import KRFRank.MinimalPositive
import KRFRank.AllWeightBounds
import KRFRank.FastSlice
import KRFRank.TwoLevels
import KRFRank.RegularTest
import KRFRank.MixedSpeeds
import KRFRank.TraceGap
import KRFRank.CriticalWidth
import KRFRank.FastOscillation
import KRFRank.InteriorCritical
import KRFRank.AdjacentWeights
import KRFRank.LargeStep
import KRFRank.SharpBounds
import KRFRank.SaddleRanks
import KRFRank.ThreeSharp
import KRFRank.ThreeWidth
import KRFRank.FourLevels
import KRFRank.ExceptionalBound
import KRFRank.ExtremeNullity
import KRFRank.MassNullity
import KRFRank.SixResonance
import KRFRank.FastPair
import KRFRank.MorseSix
import KRFRank.DominantWeight
import KRFRank.SixSpectrum
import KRFRank.CompactSix
import KRFRank.LocalSphere
import KRFRank.GlobalAlternative
import KRFRank.PastTrace
import KRFRank.StrictObstruction
import KRFRank.NoncompactSixLimit
import KRFRank.CompactObstructions
import KRFRank.FieldMotion
import KRFRank.ImmersionObstruction
import KRFRank.RankEight
import KRFRank.FixedDeficit
import KRFRank.FixedHamiltonian
import KRFRank.NoDeficit
import KRFRank.IntrinsicObstruction
import KRFRank.UniformFrankel
import KRFRank.SlowDimension
import KRFRank.SlowFailure
import KRFRank.Paper33
import KRFPast.EveryDimension
import KRFRank.ParallelCriterion
import KRFRank.RoundLine
import KRFRank.EvolutionFour
import KRFRank.ScalarFour
import KRFRank.OrthogonalNull
import KRFRank.NullRay
import KRFRank.Spheres
import KRFSphere.Disk
import KRFRank.Compact
import KRFRank.CompactModel
import KRFRank.Classification
import KRFRank.Foliation
import KRFRank.Pinching
import KRFRank.Nonexact
import KRFIdentify.ExactProduct
import KRFIdentify.LeviProduct
import KRFSphere.CompactMap
import KRFSphere.DbarUniform
import KRFSphere.GraphSphere
import KRFSphere.TamingLimit
import KRFRank.SmallPSH
import KRFRank.ExactRank
import KRFIdentify.LowDescent
import KRFIdentify.Initial
import KRFIdentify.InitialGap
import KRFPast.Inclusive
import Lean.Util.CollectAxioms

/-! # Audit every declaration in every imported continuation module -/

open Lean
set_option maxHeartbeats 5000000 in
run_cmd do
  let h := (← getEnv).header
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut mods : Nat := 0
  for mod in h.moduleNames, data in h.moduleData do
    unless (`KRFSpacetime).isPrefixOf mod || (`KRFShrinker).isPrefixOf mod ||
        (`KRFComplex).isPrefixOf mod || (`KRFFactor).isPrefixOf mod ||
        (`KRFCover).isPrefixOf mod || (`KRFSphere).isPrefixOf mod ||
        (`KRFIdentify).isPrefixOf mod || (`KRFSurface).isPrefixOf mod ||
        (`KRFRank).isPrefixOf mod do
      continue
    mods := mods + 1
    for name in data.constNames do
      let axs ← Lean.collectAxioms name
      for ax in axs do
        unless allowed.contains ax do
          throwError "{name} depends on {ax}"
      count := count + 1
    logInfo m!"{mod}  {data.constNames.size} declarations"
  unless mods > 0 ∧ count > 0 do
    throwError "Empty audit"
  logInfo m!"PASS. Checked {count} declarations in {mods} modules."

#print axioms AncientKRF.Backward.flat_or_prescribed
#print axioms AncientKRF.Backward.spacetime_potential
#print axioms AncientKRF.Backward.mass_on_window
#print axioms AncientKRF.Backward.flat_or_spacetime
#print axioms AncientKRF.Backward.density_integral
#print axioms AncientKRF.Reduced.terminal_minimizer
#print axioms AncientKRF.Reduced.trace_lower_test
#print axioms AncientKRF.Reduced.length_hj_of_mdifferentiableAt_terminal
#print axioms AncientKRF.Reduced.conjugate_heat_lower_test_pullback
#print axioms AncientKRF.Backward.shrinker_at_one_of_heat_hj
#print axioms AncientKRF.Backward.limit_tests
#print axioms AncientKRF.Backward.density_upper_test
#print axioms AncientKRF.Backward.hj_of_smooth
#print axioms AncientKRF.Backward.shrinker_at_one_of_heat
#print axioms AncientKRF.Backward.weak_le_of_lip
#print axioms AncientKRF.Backward.shrinker_at_one_of_weak
#print axioms AncientKRF.Reduced.scalar_retime
#print axioms AncientKRF.Reduced.time_correction
#print axioms AncientKRF.Reduced.sqrt_shift_space
#print axioms AncientKRF.Reduced.length_time_slope
#print axioms AncientKRF.Backward.limit_sqrt_reference
#print axioms AncientKRF.Backward.density_lip
#print axioms AncientKRF.Backward.limit_weak_le
#print axioms AncientKRF.Backward.shrinker_of_weak_eq
#print axioms AncientKRF.Backward.density_gradient
#print axioms AncientKRF.Backward.limit_inner_le
#print axioms AncientKRF.Backward.integrable_density
#print axioms AncientKRF.Backward.cutoff_mass
#print axioms AncientKRF.Backward.cutoff_flux
#print axioms AncientKRF.Backward.cutoff_defect
#print axioms AncientKRF.Backward.tensor_le
#print axioms AncientKRF.Backward.tensor_eq
#print axioms AncientKRF.Backward.weak_eq_of_extension
#print axioms AncientKRF.Backward.heat_extension
#print axioms AncientKRF.Backward.shrinker_on_window
#print axioms AncientKRF.Backward.shrinker_at_one
#check AncientKRF.Backward.flat_or_shrinker
#print axioms AncientKRF.Backward.flat_or_shrinker
#print axioms AncientKRF.Parallel.matrix_c1
#print axioms AncientKRF.Parallel.smooth_matrix_limit
#print axioms AncientKRF.LocalEquation.jets
#print axioms AncientKRF.Parallel.action_gamma_converges
#print axioms AncientKRF.Parallel.matrix_jets
#print axioms AncientKRF.Parallel.smooth_subsequence
#print axioms AncientKRF.Backward.smooth_complex_subsequence
#print axioms AncientKRF.Backward.simultaneous_shrinker
#check AncientKRF.Backward.flat_or_kahler_shrinker
#print axioms AncientKRF.Backward.flat_or_kahler_shrinker
#print axioms AncientKRF.AncientFlow.KappaSolution.compact_positive
#print axioms AncientKRF.AncientFlow.KappaSolution.lifted
#print axioms AncientKRF.AncientFlow.IsTypeI.lifted
#print axioms AncientKRF.Factor.slice_hessian
#print axioms AncientKRF.Factor.slice_shrinker
#print axioms AncientKRF.Factor.factor_shrinker
#print axioms AncientKRF.Factor.factor_sublevel
#print axioms AncientKRF.Factor.product_ball
#print axioms AncientKRF.Factor.factor_bounds
#print axioms AncientKRF.Factor.noncollapsed_of_flat_right
#print axioms AncientKRF.Cover.representatives
#print axioms AncientKRF.Cover.image_le
#print axioms AncientKRF.Cover.packing
#print axioms AncientKRF.Cover.displacement
#print axioms AncientKRF.Cover.card_bound
#check AncientKRF.AncientFlow.KappaSolution.finite_pi_one
#print axioms AncientKRF.AncientFlow.KappaSolution.finite_pi_one
#print axioms AncientKRF.AncientFlow.KappaSolution.deck_finite_order
#check AncientKRF.Cover.descend
#print axioms AncientKRF.Cover.parallel_at
#print axioms AncientKRF.Cover.rotate_along
#print axioms AncientKRF.Cover.fixed_point
#print axioms AncientKRF.Cover.positive_holomorphic
#print axioms AncientKRF.Cover.Split.exists_prod_diffeomorph_of_mfderiv_off_diagonal_zero
#print axioms AncientKRF.Cover.split_isometry
#print axioms AncientKRF.Cover.orbit_average
#print axioms AncientKRF.Cover.euclidean_fixed
#print axioms AncientKRF.Cover.fixed_on_product
#print axioms AncientKRF.Cover.deck_on_model
#print axioms AncientKRF.Cover.project_model
#print axioms AncientKRF.Cover.deck_trivial
#print axioms AncientKRF.Cover.descend
#print axioms AncientKRF.Cover.proper_projection
#print axioms AncientKRF.Cover.compact_cover
#check AncientKRF.Sphere.no_sphere
#print axioms AncientKRF.Sphere.partial_symm
#print axioms AncientKRF.Sphere.Holomorphic.rotate
#print axioms AncientKRF.Sphere.Holomorphic.harmonic
#print axioms AncientKRF.Sphere.subharmonic_le
#print axioms AncientKRF.Sphere.Holomorphic.laplacian
#print axioms AncientKRF.Sphere.Holomorphic.constant
#print axioms AncientKRF.Sphere.no_sphere
#print axioms AncientKRF.Sphere.Holomorphic.push
#print axioms AncientKRF.Sphere.constant_in_chart
#print axioms AncientKRF.Sphere.eventually_distinct
#print axioms AncientKRF.Backward.comparison_excludes_curves
#check AncientKRF.Backward.constant_limit_of_curves
#print axioms AncientKRF.Backward.constant_limit_of_curves
#check AncientKRF.Factor.nonflat_pair
#print axioms AncientKRF.Factor.detect_bk
#print axioms AncientKRF.Factor.visible_dilations
#print axioms AncientKRF.Factor.nonflat_limit
#print axioms AncientKRF.Factor.sequence_inj
#print axioms AncientKRF.Factor.sequence_seed
#print axioms AncientKRF.Factor.marked_limit
#print axioms AncientKRF.Factor.MarkedLimit.nonflat
#print axioms AncientKRF.Factor.MarkedLimit.complex_limit
#print axioms AncientKRF.Factor.MarkedLimit.kahler
#print axioms AncientKRF.Factor.MarkedLimit.bk
#print axioms AncientKRF.Factor.MarkedLimit.bounded
#print axioms AncientKRF.Factor.MarkedLimit.smooth_complex
#print axioms AncientKRF.Factor.MarkedLimit.excludes_curves
#print axioms AncientKRF.Factor.product_noncollapsed
#print axioms AncientKRF.Factor.product_scaled
#print axioms AncientKRF.Factor.uniform_balls
#print axioms AncientKRF.Factor.paired_windows
#print axioms AncientKRF.Factor.simultaneous_slices
#print axioms AncientKRF.Factor.nonflat_pair
#print axioms AncientKRF.Identify.separates
#print axioms AncientKRF.Identify.coordinates
#print axioms AncientKRF.Identify.diffeomorph_of_dist
#print axioms AncientKRF.Identify.Realization.unique
#print axioms AncientKRF.Identify.Charts.realize
#print axioms AncientKRF.Identify.Charts.identify
#print axioms AncientKRF.Identify.Charts.prod
#print axioms AncientKRF.Backward.anchor_charts
#print axioms AncientKRF.Factor.dilate_split
#print axioms AncientKRF.Factor.identify_pair
#print axioms AncientKRF.Factor.not_euclidean
#check AncientKRF.Factor.nonflat_shrinker
#print axioms AncientKRF.Factor.nonflat_shrinker
#print axioms AncientKRF.Factor.kahler_left
#print axioms AncientKRF.Factor.kahler_right
#print axioms AncientKRF.Factor.geometry_slices
#print axioms AncientKRF.Factor.changeModel
#print axioms AncientKRF.Factor.leftFlow
#print axioms AncientKRF.Factor.rightFlow
#print axioms AncientKRF.Factor.inherit_flows
#print axioms AncientKRF.Factor.flat_factors
#print axioms AncientKRF.Factor.replace_flat
#print axioms AncientKRF.Sphere.StrictPSH.no_compact_open
#print axioms AncientKRF.Sphere.approximation
#print axioms AncientKRF.Sphere.Shrinker.compact_surface
#print axioms AncientKRF.Sphere.Shrinker.four_le
#print axioms AncientKRF.Backward.flat_or_sphere_free
#print axioms AncientKRF.Factor.split_alternative
#print axioms AncientKRF.Factor.small_whole
#check AncientKRF.Factor.split_small_right
#print axioms AncientKRF.Factor.split_small_right
#print axioms AncientKRF.Cover.simply_of_positive
#print axioms AncientKRF.Surface.real_solution
#check AncientKRF.Surface.round
#print axioms AncientKRF.Surface.round
#print axioms AncientKRF.Parallel.kahler_unique
#print axioms AncientKRF.symmetry_holomorphic
#print axioms AncientKRF.Surface.reflection
#check AncientKRF.Surface.theorem_3_3
#print axioms AncientKRF.Surface.theorem_3_3
#print axioms AncientKRF.Sphere.scalar_cutoff
#print axioms AncientKRF.Sphere.Shrinker.compact_of_positive
#print axioms AncientKRF.Sphere.Shrinker.null_direction
#print axioms AncientKRF.RankMP.stationary
#check AncientKRF.Sphere.parallel_ricci_kernel
#print axioms AncientKRF.Sphere.parallel_ricci_kernel
#print axioms AncientKRF.Sphere.split_null
#print axioms AncientKRF.Sphere.Curved.alternative
#print axioms AncientKRF.Sphere.Curved.remove
#print axioms AncientKRF.Sphere.positive_factor
#print axioms AncientKRF.Sphere.Curved.lift
#check AncientKRF.Sphere.Shrinker.compact_piece
#print axioms AncientKRF.Sphere.Shrinker.compact_piece
#print axioms AncientKRF.Surface.conformal_chart
#print axioms AncientKRF.Surface.orient_chart
#print axioms AncientKRF.Sphere.Curved.riemann_sphere
#print axioms AncientKRF.Surface.stereo_reciprocal
#print axioms AncientKRF.Surface.PoleChart.holomorphic
#check AncientKRF.Sphere.AffineSphere.two_charts
#print axioms AncientKRF.Sphere.AffineSphere.two_charts
#check AncientKRF.Sphere.Shrinker.sphere_four
#print axioms AncientKRF.Sphere.Shrinker.sphere_four
#print axioms AncientKRF.Sphere.Shrinker.four_obstruction
#print axioms AncientKRF.AncientFlow.past_gauge
#print axioms AncientKRF.RankMP.PastHeat.rank_le
#print axioms AncientKRF.RankMP.PastHeat.parallel_kernel
#check AncientKRF.AncientFlow.past_rank
#print axioms AncientKRF.AncientFlow.past_rank
#print axioms AncientKRF.ParallelRicciKernel.compact_rank
#print axioms AncientKRF.AncientFlow.positive_of_compact_simply_connected
#check AncientKRF.AncientFlow.KappaSolution.compact_ricci_positive
#print axioms AncientKRF.AncientFlow.KappaSolution.compact_ricci_positive
#print axioms AncientKRF.AncientFlow.KappaSolution.simply_of_compact_operator
#print axioms AncientKRF.AncientFlow.KappaSolution.preserve_isometry
#print axioms AncientKRF.AncientFlow.KappaSolution.common_kernel
#print axioms AncientKRF.AncientFlow.KappaSolution.split_plane
#print axioms AncientKRF.Product.PlaneSplit.past_solution
#print axioms AncientKRF.Descent.plane_action
#print axioms AncientKRF.Product.model_zero
#print axioms AncientKRF.Product.model_step
#print axioms AncientKRF.Product.positive_model
#print axioms AncientKRF.Product.Models.rank
#print AncientKRF.Product.RicciFactor
#print AncientKRF.Product.Models
#print AncientKRF.Classification
#check AncientKRF.AncientFlow.KappaSolution.cover_model
#print axioms AncientKRF.AncientFlow.KappaSolution.cover_model
#check AncientKRF.AncientFlow.KappaSolution.classification_or_factor
#print axioms AncientKRF.AncientFlow.KappaSolution.classification_or_factor
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_rank_lt_four
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_rank_lt_four
#print axioms AncientKRF.KahlerIdentities.null_reaction
#print axioms AncientKRF.Sectional.combination
#print axioms AncientKRF.Sectional.reaction
#print axioms AncientKRF.Sectional.drift
#print axioms AncientKRF.Sectional.normal_maximum
#print axioms AncientKRF.Sectional.spatial
#check AncientKRF.AncientFlow.positive_bisec_self
#print axioms AncientKRF.AncientFlow.positive_bisec_self
#print axioms AncientKRF.AncientFlow.positive_holomorphic
#print axioms AncientKRF.Cover.fixed_on_product_of_positive
#print axioms AncientKRF.Cover.deck_trivial_at
#print axioms AncientKRF.Cover.descend_at
#print axioms AncientKRF.Cover.simply_of_positive_at
#check AncientKRF.AncientFlow.KappaSolution.simply_of_compact
#print axioms AncientKRF.AncientFlow.KappaSolution.simply_of_compact
#check AncientKRF.AncientFlow.KappaSolution.descend_compact_factor
#print axioms AncientKRF.AncientFlow.KappaSolution.descend_compact_factor
#print axioms AncientKRF.Reduced.compact_upper
#print axioms AncientKRF.Backward.marked_ancient
#check AncientKRF.Backward.flat_or_blowdown
#print axioms AncientKRF.Backward.flat_or_blowdown
#print axioms AncientKRF.Backward.Blowdown.global_comparisons
#print axioms AncientKRF.Backward.Blowdown.compact_iff_rank
#print axioms AncientKRF.Factor.left_shrinker
#print axioms AncientKRF.Product.RicciFactor.curved_at_zero
#check AncientKRF.AncientFlow.KappaSolution.shrinking_product
#print axioms AncientKRF.AncientFlow.KappaSolution.shrinking_product
#check AncientKRF.Backward.Blowdown.product
#print axioms AncientKRF.Backward.Blowdown.product
#check AncientKRF.Backward.Blowdown.small_noncompact
#print axioms AncientKRF.Backward.Blowdown.small_noncompact
#print axioms AncientKRF.Product.Models.leaves
#print axioms AncientKRF.Backward.Blowdown.sphere_foliation
#check AncientKRF.Backward.Blowdown.four_foliation
#print axioms AncientKRF.Backward.Blowdown.four_foliation
#print axioms AncientKRF.Backward.flat_or_marked_blowdown
#print axioms AncientKRF.Backward.ricci_limit
#print axioms AncientKRF.Backward.compact_of_frequent_lower
#print axioms AncientKRF.Backward.degenerates_at_point
#print axioms AncientKRF.Backward.compact_diameter
#print axioms AncientKRF.Backward.compact_moving_limit
#print axioms AncientKRF.Backward.uniform_scaled_lower
#print AncientKRF.Backward.ScaledLower
#check AncientKRF.Backward.compact_iff_scaled
#print axioms AncientKRF.Backward.compact_iff_scaled
#print axioms AncientKRF.Transfer.null_transfer
#print axioms AncientKRF.Backward.small_limit_ball
#print AncientKRF.Backward.SmallSpace
#check AncientKRF.Backward.degenerates_on_balls
#print axioms AncientKRF.Backward.degenerates_on_balls
#print axioms AncientKRF.Backward.degenerates_on_terminal_balls
#print AncientKRF.Backward.Pinched
#print axioms AncientKRF.Backward.uniform_pinching
#check AncientKRF.Backward.compact_iff_pinched
#print axioms AncientKRF.Backward.compact_iff_pinched
#check AncientKRF.Backward.relative_degeneration
#print axioms AncientKRF.Backward.relative_degeneration
#print axioms AncientKRF.Parallel.SmoothCharts.intrinsic
#print axioms AncientKRF.Parallel.SmoothCharts.defect
#print axioms AncientKRF.Parallel.SmoothCharts.tames
#print AncientKRF.Backward.ApproxSlice
#print AncientKRF.Backward.HasSlice
#print axioms AncientKRF.Backward.ApproxSlice.immersion
#print axioms AncientKRF.Backward.Blowdown.approximate
#check AncientKRF.Backward.flat_or_slices
#print axioms AncientKRF.Backward.flat_or_slices
#print axioms AncientKRF.Sphere.one_form
#print axioms AncientKRF.Sphere.exterior_dual
#print axioms AncientKRF.Sphere.exact_divergence
#print axioms AncientKRF.Sphere.no_exact_taming
#print axioms AncientKRF.Sphere.no_exact_pullback
#print AncientKRF.Backward.ExactForm
#print AncientKRF.Backward.DistortionBound
#print axioms AncientKRF.Backward.ApproxSlice.not_exact
#check AncientKRF.Backward.euclidean_of_comparable_exact
#print axioms AncientKRF.Backward.euclidean_of_comparable_exact
#print axioms AncientKRF.Backward.flat_or_nonexact
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_exact
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_exact
#print axioms AncientKRF.Factor.MarkedLimit.excludes_compact_immersion
#print axioms AncientKRF.Factor.MarkedLimit.excludes_shrinker
#check AncientKRF.Factor.split_comparable_exact
#print axioms AncientKRF.Factor.split_comparable_exact
#check AncientKRF.Factor.split_exact
#print axioms AncientKRF.Factor.split_exact
#print axioms AncientKRF.Sphere.levi_primitive
#print axioms AncientKRF.Sphere.StrictPSH.levi_metric
#print axioms AncientKRF.Sphere.exact_trace_zero
#print axioms AncientKRF.Sphere.StrictPSH.compact_constant
#print axioms AncientKRF.Backward.euclidean_of_levi_bound
#print axioms AncientKRF.Backward.flat_or_levi_degenerates
#print axioms AncientKRF.Factor.split_levi
#check AncientKRF.Sphere.Dolbeault.sphere_solve_at
#print axioms AncientKRF.Sphere.Dolbeault.dbar_solve
#print axioms AncientKRF.Sphere.Dolbeault.extend_solve
#print axioms AncientKRF.Sphere.Dolbeault.sphere_solve_at
#print axioms AncientKRF.Sphere.Dolbeault.nonnegative_twist
#print axioms AncientKRF.Sphere.Dolbeault.tangent_chart
#print axioms AncientKRF.Sphere.Dolbeault.normal_unique
#check AncientKRF.Sphere.Dolbeault.normal_estimate
#print axioms AncientKRF.Sphere.Dolbeault.normal_estimate
#print axioms AncientKRF.Sphere.Dolbeault.normal_schauder
#print axioms AncientKRF.Sphere.Dolbeault.inverse_bound
#print axioms AncientKRF.Sphere.Dolbeault.Compatible.solution
#print axioms AncientKRF.Sphere.Dolbeault.Coeff.small_rhs
#print axioms AncientKRF.Sphere.Dolbeault.Overlap.matches
#print axioms AncientKRF.Sphere.Dolbeault.invariant
#print AncientKRF.Sphere.Dolbeault.Patch
#print AncientKRF.Sphere.Dolbeault.ComplexGraph
#check AncientKRF.Sphere.Dolbeault.graph_sphere
#print axioms AncientKRF.Sphere.Dolbeault.graph_sphere
#print axioms AncientKRF.Sphere.Dolbeault.equation_convergence
#print axioms AncientKRF.Sphere.Dolbeault.eventually_patch
#print axioms AncientKRF.Sphere.Dolbeault.smooth_positive_graph
#print axioms AncientKRF.Sphere.Dolbeault.Taming.test
#check AncientKRF.Sphere.Dolbeault.eventually_tamed_graph
#print axioms AncientKRF.Sphere.Dolbeault.eventually_tamed_graph
#print axioms AncientKRF.Sphere.Dolbeault.Exact.no_charts
#print axioms AncientKRF.Sphere.Dolbeault.TubeMap.taming
#print axioms AncientKRF.Sphere.Dolbeault.Exact.no_atlas
#print axioms AncientKRF.Sphere.Dolbeault.Exact.no_tamed_tube
#print axioms AncientKRF.Sphere.Dolbeault.readJ_convergence
#print axioms AncientKRF.Sphere.Dolbeault.readJ_smooth
#print axioms AncientKRF.Sphere.Dolbeault.readJ_overlap
#print axioms AncientKRF.Sphere.Dolbeault.ProductChart.tubes
#print axioms AncientKRF.Sphere.Dolbeault.of_product
#check AncientKRF.Sphere.Dolbeault.Exact.no_spherical_limit
#print axioms AncientKRF.Sphere.Dolbeault.Exact.no_spherical_limit
#print axioms AncientKRF.Backward.Blowdown.no_two
#check AncientKRF.Backward.Blowdown.rank_of_exact
#print axioms AncientKRF.Backward.Blowdown.rank_of_exact
#print axioms AncientKRF.Backward.flat_or_large_exact
#check AncientKRF.Backward.euclidean_of_small_exact
#print axioms AncientKRF.Backward.euclidean_of_small_exact
#print axioms AncientKRF.Backward.euclidean_of_small_psh
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_small_psh
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_small_psh
#print axioms AncientKRF.Sphere.Dolbeault.Exact.no_compared_charts
#print axioms AncientKRF.Sphere.Dolbeault.Exact.no_spherical_cover
#print AncientKRF.Sphere.StaticModel
#check AncientKRF.Sphere.Curved.split_noncompact
#print axioms AncientKRF.Sphere.Curved.split_noncompact
#print axioms AncientKRF.Sphere.Curved.large_limit
#print axioms AncientKRF.Factor.MarkedLimit.large_of_exact
#print axioms AncientKRF.Factor.split_low_exact
#check AncientKRF.Factor.split_low_psh
#print axioms AncientKRF.Factor.split_low_psh
#check AncientKRF.Factor.descend_low_psh
#print axioms AncientKRF.Factor.descend_low_psh
#print axioms AncientKRF.Factor.theorem_3_3_of_small_split
#print axioms AncientKRF.Sphere.Dolbeault.Exact.restrict
#check AncientKRF.AncientFlow.KappaSolution.euclidean_of_exact_rank
#print axioms AncientKRF.AncientFlow.KappaSolution.euclidean_of_exact_rank
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_psh_rank
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_psh_rank
#print axioms AncientKRF.Factor.pairing_derivative
#print axioms AncientKRF.Factor.normal_bochner
#print axioms AncientKRF.Factor.levi_natural
#print axioms AncientKRF.Factor.compact_normal
#print axioms AncientKRF.Factor.normal_gradient
#print axioms AncientKRF.Factor.mixed_ricci
#print axioms AncientKRF.Factor.FiberData.mixed
#print axioms AncientKRF.Factor.covector_zero
#print axioms AncientKRF.Factor.orthogonal_past
#print axioms AncientKRF.Factor.FiberData.past
#print axioms AncientKRF.Factor.product_orthogonal_past
#print axioms AncientKRF.Factor.difference_rotate_right
#print axioms AncientKRF.Factor.OrthogonalBlocks.mixed
#print axioms AncientKRF.Factor.OrthogonalBlocks.product
#check AncientKRF.Factor.fixed_product
#print axioms AncientKRF.Factor.fixed_product
#check AncientKRF.Factor.descend_initial
#print axioms AncientKRF.Factor.descend_initial
#print axioms AncientKRF.Factor.descend_low_initial
#check AncientKRF.Factor.theorem_3_3_of_small_initial
#print axioms AncientKRF.Factor.theorem_3_3_of_small_initial
#check AncientKRF.AncientFlow.KappaSolution.cover_exact_alternative
#print axioms AncientKRF.AncientFlow.KappaSolution.cover_exact_alternative
#print axioms AncientKRF.AncientFlow.KappaSolution.euclidean_of_cover_exact_rank
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_cover_psh_rank
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_point_initial
#print axioms AncientKRF.Sphere.Curved.positive_directions
#print axioms AncientKRF.Factor.MarkedLimit.directions_of_exact
#print axioms AncientKRF.Factor.MarkedLimit.transfer_positive
#print axioms AncientKRF.Factor.product_rank_bound
#print axioms AncientKRF.Factor.nonflat_rank_gap
#check AncientKRF.Factor.initial_exact_gap
#print axioms AncientKRF.Factor.initial_exact_gap
#print axioms AncientKRF.Factor.descend_initial_rank
#check AncientKRF.Factor.theorem_3_3_of_initial_rank
#print axioms AncientKRF.Factor.theorem_3_3_of_initial_rank
#print axioms AncientKRF.Factor.uniform_positive_ricci
#print axioms AncientKRF.Factor.metric_transfer
#print axioms AncientKRF.Factor.positive_in_chart
#print axioms AncientKRF.Sphere.Curved.positive_slice
#print axioms AncientKRF.Factor.MarkedLimit.slice_of_exact
#print axioms AncientKRF.Factor.MarkedLimit.transfer_slice
#print axioms AncientKRF.Product.Models.project_positive
#print axioms AncientKRF.Product.Models.compact_of_full
#print axioms AncientKRF.Sphere.Dolbeault.Exact.derivative_zero
#print axioms AncientKRF.Factor.compact_factor_bound
#print axioms AncientKRF.Factor.compact_of_product_slice
#print axioms AncientKRF.Factor.nonflat_positive_slice
#check AncientKRF.Factor.nonflat_holomorphic_gap
#print axioms AncientKRF.Factor.nonflat_holomorphic_gap
#print axioms AncientKRF.Product.Models.ricci_leaves
#print axioms AncientKRF.Backward.Blowdown.positive_slice
#print axioms AncientKRF.Product.Models.compact_of_positive_lift
#check AncientKRF.Backward.Blowdown.rank_alternative
#print axioms AncientKRF.Backward.Blowdown.rank_alternative
#print axioms AncientKRF.ricci_chart_pullback
#print axioms AncientKRF.Backward.compare_scaled
#print axioms AncientKRF.Backward.lower_of_compact_model
#print axioms AncientKRF.Backward.Blowdown.plane_limit
#check AncientKRF.Backward.Blowdown.compact_model_iff
#print axioms AncientKRF.Backward.Blowdown.compact_model_iff
#check AncientKRF.Backward.compact_model_iff_planes
#print axioms AncientKRF.Backward.compact_model_iff_planes
#print axioms AncientKRF.Sphere.Curved.riemann_sphere_at
#print axioms AncientKRF.Sphere.Dolbeault.twoCharts_at
#check AncientKRF.Sphere.Dolbeault.embedded_graph
#print axioms AncientKRF.Sphere.Dolbeault.embedded_graph
#check AncientKRF.Backward.Blowdown.sphere_at
#print axioms AncientKRF.Backward.Blowdown.sphere_at
#check AncientKRF.Backward.compact_model_or_spheres
#print axioms AncientKRF.Backward.compact_model_or_spheres
#check AncientKRF.Backward.spheres_of_noncompact_four
#print axioms AncientKRF.Backward.spheres_of_noncompact_four
#print axioms AncientKRF.Sphere.levi_primitive_value
#print axioms AncientKRF.Sphere.Calculus.mixed
#print axioms AncientKRF.Sphere.Calculus.strict_max
#print axioms AncientKRF.Sphere.Calculus.strict_max_form
#print axioms AncientKRF.Sphere.Calculus.orientation
#print axioms AncientKRF.Sphere.Calculus.max_levi_on
#check AncientKRF.Sphere.Calculus.contact
#print axioms AncientKRF.Sphere.Calculus.contact
#print AncientKRF.Sphere.Ray.BisectionalNullRay
#print axioms AncientKRF.Sphere.Calculus.normal_contact
#print axioms AncientKRF.Sphere.Ray.index_bound
#print axioms AncientKRF.Sphere.Ray.parallel
#print axioms AncientKRF.Sphere.Ray.weighted
#print axioms AncientKRF.Sphere.Ray.weighted_vanishing
#print axioms AncientKRF.Sphere.Ray.pair_value
#print axioms AncientKRF.Sphere.Ray.weighted_pair
#check AncientKRF.Sphere.Ray.parallel_null
#print axioms AncientKRF.Sphere.Ray.parallel_null
#print axioms AncientKRF.Sphere.Ray.from_busemann
#check AncientKRF.Sphere.Ray.of_sphere
#print axioms AncientKRF.Sphere.Ray.of_sphere
#print axioms AncientKRF.Backward.SphereAt.null_ray
#check AncientKRF.Backward.null_ray_of_noncompact_four
#print axioms AncientKRF.Backward.null_ray_of_noncompact_four
#print axioms AncientKRF.Product.RicciFactor.spheres_and_null_rays
#check AncientKRF.AncientFlow.KappaSolution.rank_four_obstruction
#print axioms AncientKRF.AncientFlow.KappaSolution.rank_four_obstruction
#print AncientKRF.OrthogonalNull
#print axioms AncientKRF.Sphere.Calculus.normal_contact_at
#print axioms AncientKRF.Sphere.Ray.from_busemann_at
#print axioms AncientKRF.Sphere.Ray.ray_lower
#print axioms AncientKRF.Sphere.Calculus.lower_test
#print axioms AncientKRF.Sphere.Ray.subharmonic
#print axioms AncientKRF.Sphere.Calculus.projection
#print axioms AncientKRF.Sphere.Calculus.local_perturb
#print axioms AncientKRF.Sphere.Calculus.nearest_max
#print axioms AncientKRF.Sphere.Calculus.continuous_test
#print axioms AncientKRF.Sphere.Calculus.increasing_test
#print axioms AncientKRF.Sphere.Calculus.derivative_plane
#print axioms AncientKRF.Sphere.Calculus.test_germ
#check AncientKRF.Sphere.Calculus.const_near_max
#print axioms AncientKRF.Sphere.Calculus.const_near_max
#check AncientKRF.Sphere.Ray.constant
#print axioms AncientKRF.Sphere.Ray.constant
#check AncientKRF.Sphere.Ray.of_sphere_at
#print axioms AncientKRF.Sphere.Ray.of_sphere_at
#print axioms AncientKRF.Backward.SphereAt.null_ray_here
#check AncientKRF.Backward.null_ray_at_of_noncompact_four
#print axioms AncientKRF.Backward.null_ray_at_of_noncompact_four
#print axioms AncientKRF.orthogonal_null_of_rank_drop
#check AncientKRF.AncientFlow.KappaSolution.orthogonal_null_four
#print axioms AncientKRF.AncientFlow.KappaSolution.orthogonal_null_four
#check AncientKRF.AncientFlow.KappaSolution.compact_of_positive_orthogonal_four
#print axioms AncientKRF.AncientFlow.KappaSolution.compact_of_positive_orthogonal_four
#print AncientKRF.Sphere.Ray.RayWith
#print AncientKRF.Sphere.Ray.RealNull
#print AncientKRF.TwoPlanes.ProductAt
#print AncientKRF.TwoPlanes.density
#print axioms AncientKRF.Sphere.Ray.positive_test
#print axioms AncientKRF.Sphere.Ray.nonpos_of_gain
#print axioms AncientKRF.Sphere.Ray.gain_bound
#print axioms AncientKRF.Sphere.Ray.field_zero
#print axioms AncientKRF.Sphere.Ray.field_mixed
#print axioms AncientKRF.Sphere.Ray.real_of_sphere_at
#check AncientKRF.Backward.real_null_ray_at_of_noncompact_four
#print axioms AncientKRF.Backward.real_null_ray_at_of_noncompact_four
#print axioms AncientKRF.KahlerIdentities.expand_four_of_real_null
#print axioms AncientKRF.TwoPlanes.product_of_null
#print axioms AncientKRF.TwoPlanes.ProductAt.bivector
#check AncientKRF.AncientFlow.KappaSolution.pointwise_product_four
#print axioms AncientKRF.AncientFlow.KappaSolution.pointwise_product_four
#check AncientKRF.AncientFlow.KappaSolution.operator_nonnegative_four
#print axioms AncientKRF.AncientFlow.KappaSolution.operator_nonnegative_four
#print axioms AncientKRF.AncientFlow.KappaSolution.sectional_nonnegative_four
#print axioms AncientKRF.Backward.Blowdown.scalar_one
#check AncientKRF.Backward.scalar_on_balls_four
#print axioms AncientKRF.Backward.scalar_on_balls_four
#check AncientKRF.Backward.scalar_on_terminal_balls_four
#print axioms AncientKRF.Backward.scalar_on_terminal_balls_four
#check AncientKRF.Backward.scalar_tendsto_one_four
#print axioms AncientKRF.Backward.scalar_tendsto_one_four
#print axioms AncientKRF.TwoPlanes.ProductAt.ricci
#print axioms AncientKRF.TwoPlanes.ProductAt.scalar
#check AncientKRF.TwoPlanes.ProductAt.density_eq
#print axioms AncientKRF.TwoPlanes.ProductAt.density_eq
#print axioms AncientKRF.TwoPlanes.ProductAt.density_pos
#print axioms AncientKRF.TwoPlanes.mixed_rough
#print axioms AncientKRF.TwoPlanes.derivative_zero
#print axioms AncientKRF.TwoPlanes.mixed_derivative
#print axioms AncientKRF.TwoPlanes.VanishingMixed.transverse
#print axioms AncientKRF.TwoPlanes.VanishingMixed.dRic_transverse
#check AncientKRF.TwoPlanes.VanishingMixed.gradient_eq
#print axioms AncientKRF.TwoPlanes.VanishingMixed.gradient_eq
#print axioms AncientKRF.TwoPlanes.ProductAt.reaction_identity
#print axioms AncientKRF.TwoPlanes.density_jet
#check AncientKRF.AncientFlow.KappaSolution.mixed_vanishing_four
#print axioms AncientKRF.AncientFlow.KappaSolution.mixed_vanishing_four
#check AncientKRF.AncientFlow.KappaSolution.density_four
#print axioms AncientKRF.AncientFlow.KappaSolution.density_four
#check AncientKRF.AncientFlow.KappaSolution.density_evolution_four
#print axioms AncientKRF.AncientFlow.KappaSolution.density_evolution_four
#print axioms AncientKRF.ParabolicComparison.repeated_square
#print axioms AncientKRF.ParabolicComparison.parameters
#print axioms AncientKRF.ParabolicComparison.high_upper
#print axioms AncientKRF.ParabolicComparison.upper
#print axioms AncientKRF.ParabolicComparison.confined
#print axioms AncientKRF.ParabolicComparison.no_contact
#print axioms AncientKRF.ParabolicComparison.dominated
#check AncientKRF.ParabolicComparison.liouville
#print axioms AncientKRF.ParabolicComparison.liouville
#print axioms AncientKRF.TwoPlanes.productDensity_cont
#check AncientKRF.AncientFlow.KappaSolution.density_zero_past_four
#print axioms AncientKRF.AncientFlow.KappaSolution.density_zero_past_four
#check AncientKRF.Product.RicciFactor.compact_four
#print axioms AncientKRF.Product.RicciFactor.compact_four
#print axioms AncientKRF.Product.RicciFactor.compact_small
#check AncientKRF.AncientFlow.KappaSolution.compact_model_of_rank_lt_six
#print axioms AncientKRF.AncientFlow.KappaSolution.compact_model_of_rank_lt_six
#check AncientKRF.AncientFlow.KappaSolution.rank_four_compact
#print axioms AncientKRF.AncientFlow.KappaSolution.rank_four_compact
#print AncientKRF.Surface.ShrinkingRound
#print axioms AncientKRF.Product.RicciFactor.round_two
#check AncientKRF.AncientFlow.KappaSolution.flat_or_round_line
#print axioms AncientKRF.AncientFlow.KappaSolution.flat_or_round_line
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_noncompact_small
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_noncompact_small
#print axioms AncientKRF.Symmetry.Reflection.unique
#print axioms AncientKRF.Symmetry.Reflection.involutive
#print axioms AncientKRF.Symmetry.fixed_reflection
#check AncientKRF.Symmetry.compact_iff_early
#print axioms AncientKRF.Symmetry.compact_iff_early
#print axioms AncientKRF.Continuation.System.cover
#print axioms AncientKRF.Continuation.System.global
#print axioms AncientKRF.Symmetry.ExtendsLocally.global
#print axioms AncientKRF.Symmetry.ExtendsLocally.reflect
#print axioms AncientKRF.Symmetry.compact_of_local
#print axioms AncientKRF.Symmetry.exp_inner_self
#print axioms AncientKRF.Symmetry.normals
#print axioms AncientKRF.Symmetry.Normal.move_center
#print axioms AncientKRF.Symmetry.Normal.move_inner
#print axioms AncientKRF.Symmetry.iso_matches
#print axioms AncientKRF.Symmetry.ParallelRadial.local_reflections
#print axioms AncientKRF.Symmetry.compact_of_parallel_past
#print AncientKRF.Symmetry.ParallelCurvature
#print axioms AncientKRF.Symmetry.ParallelCurvature.radial
#print axioms AncientKRF.Symmetry.compact_of_nabla_zero
#check AncientKRF.Symmetry.Reflection.odd_derivative
#print axioms AncientKRF.Symmetry.Reflection.odd_derivative
#print axioms AncientKRF.Symmetry.nabla_zero
#check AncientKRF.Symmetry.compact_iff_nabla_zero
#print axioms AncientKRF.Symmetry.compact_iff_nabla_zero
#print axioms AncientKRF.Symmetry.ParallelRadial.lower
#print axioms AncientKRF.Symmetry.ParallelRadial.uniform
#check AncientKRF.Symmetry.ParallelRadial.compact
#print axioms AncientKRF.Symmetry.ParallelRadial.compact
#print axioms AncientKRF.Symmetry.euclidean_derivative
#check AncientKRF.Product.Models.parallel_iff_factor
#print axioms AncientKRF.Product.Models.parallel_iff_factor
#print axioms AncientKRF.Classification.parallel
#print axioms AncientKRF.AncientFlow.parallel_lifted
#print axioms AncientKRF.Product.RicciFactor.compact_of_parallel
#check AncientKRF.Product.RicciFactor.symmetric_iff_parallel
#print axioms AncientKRF.Product.RicciFactor.symmetric_iff_parallel
#check AncientKRF.AncientFlow.KappaSolution.compact_model_of_parallel
#print axioms AncientKRF.AncientFlow.KappaSolution.compact_model_of_parallel
#check AncientKRF.AncientFlow.KappaSolution.classification_iff_parallel_past
#print axioms AncientKRF.AncientFlow.KappaSolution.classification_iff_parallel_past
#check AncientKRF.AncientFlow.KappaSolution.classification_iff_parallel
#print axioms AncientKRF.AncientFlow.KappaSolution.classification_iff_parallel
#print axioms AncientKRF.KahlerIdentities.mixed_minor
#print axioms AncientKRF.KahlerIdentities.reaction4_difference
#print axioms AncientKRF.KahlerIdentities.reaction4_bound
#print axioms AncientKRF.TwoPlanes.lap_bound
#print axioms AncientKRF.TwoPlanes.remote_max
#print axioms AncientKRF.TwoPlanes.pair_drift
#print axioms AncientKRF.TwoPlanes.time_max
#print axioms AncientKRF.TwoPlanes.drift_extremum
#print axioms AncientKRF.TwoPlanes.no_negative
#check AncientKRF.TwoPlanes.difference_nonneg
#print axioms AncientKRF.TwoPlanes.difference_nonneg
#print axioms AncientKRF.KahlerIdentities.lines_representation
#print axioms AncientKRF.KahlerIdentities.span_operator
#print axioms AncientKRF.TwoPlanes.operator_of_difference
#check AncientKRF.AncientFlow.KappaSolution.operator_four
#print axioms AncientKRF.AncientFlow.KappaSolution.operator_four
#print axioms AncientKRF.Product.Models.operator_of_factor
#check AncientKRF.AncientFlow.KappaSolution.operator_of_rank_lt_six
#print axioms AncientKRF.AncientFlow.KappaSolution.operator_of_rank_lt_six
#check AncientKRF.AncientFlow.KappaSolution.sectional_of_rank_lt_six
#print axioms AncientKRF.AncientFlow.KappaSolution.sectional_of_rank_lt_six
#print axioms AncientKRF.KahlerIdentities.difference_section
#print axioms AncientKRF.TwoPlanes.contact_unscaled
#print axioms AncientKRF.TwoPlanes.minor_contact
#print axioms AncientKRF.TwoPlanes.section_of_minor
#print axioms AncientKRF.TwoPlanes.product_of_primitive
#print axioms AncientKRF.TwoPlanes.product_of_sectional_zero
#check AncientKRF.AncientFlow.KappaSolution.product_of_flat_section_four
#print axioms AncientKRF.AncientFlow.KappaSolution.product_of_flat_section_four
#check AncientKRF.AncientFlow.KappaSolution.product_iff_section_four
#print axioms AncientKRF.AncientFlow.KappaSolution.product_iff_section_four
#print axioms AncientKRF.TwoPlanes.value_orth
#print axioms AncientKRF.TwoPlanes.value_orth_J
#print axioms AncientKRF.TwoPlanes.section_range
#print axioms AncientKRF.TwoPlanes.value_drift
#print axioms AncientKRF.TwoPlanes.value_lap_bound
#print axioms AncientKRF.TwoPlanes.value_time
#print axioms AncientKRF.TwoPlanes.value_reaction
#check AncientKRF.TwoPlanes.section_comparison
#print axioms AncientKRF.TwoPlanes.section_comparison
#print axioms AncientKRF.TwoPlanes.section_preserved
#print axioms AncientKRF.TwoPlanes.SectionLower.sectional
#print axioms AncientKRF.TwoPlanes.uniform_section_lower
#print axioms AncientKRF.TwoPlanes.positive_cylinder
#print axioms AncientKRF.TwoPlanes.annulus_test
#print axioms AncientKRF.TwoPlanes.spread_annulus
#print axioms AncientKRF.TwoPlanes.spread_spatial
#print axioms AncientKRF.AncientFlow.KappaSolution.positive_iff_no_product_four
#print axioms AncientKRF.AncientFlow.KappaSolution.positive_spreads_four
#check AncientKRF.AncientFlow.KappaSolution.product_past_four
#print axioms AncientKRF.AncientFlow.KappaSolution.product_past_four
#check AncientKRF.AncientFlow.KappaSolution.positive_or_product_past_four
#print axioms AncientKRF.AncientFlow.KappaSolution.positive_or_product_past_four
#print axioms AncientKRF.TwoPlanes.VanishingMixed.parallel_of_scalar
#print axioms AncientKRF.AncientFlow.KappaSolution.mixed_of_product_four
#check AncientKRF.AncientFlow.KappaSolution.scalar_criterion_at_four
#print axioms AncientKRF.AncientFlow.KappaSolution.scalar_criterion_at_four
#check AncientKRF.AncientFlow.KappaSolution.product_density_past
#print axioms AncientKRF.AncientFlow.KappaSolution.product_density_past
#check AncientKRF.AncientFlow.KappaSolution.classification_iff_scalar_past_four
#print axioms AncientKRF.AncientFlow.KappaSolution.classification_iff_scalar_past_four
#check AncientKRF.AncientFlow.KappaSolution.rank_four_alternative
#print axioms AncientKRF.AncientFlow.KappaSolution.rank_four_alternative
#print axioms AncientKRF.TwoPlanes.VanishingMixed.formula
#print axioms AncientKRF.TwoPlanes.ProductAt.section_variation_bound
#print axioms AncientKRF.TwoPlanes.ProductSlice.null_transport
#print axioms AncientKRF.TwoPlanes.ProductSlice.frame_transport
#check AncientKRF.AncientFlow.KappaSolution.product_slice_four
#print axioms AncientKRF.AncientFlow.KappaSolution.product_slice_four
#print axioms AncientKRF.Continuation.RankOne.global_root
#print axioms AncientKRF.TwoPlanes.ProductSlice.split_kernel
#print axioms AncientKRF.TwoPlanes.ProductSlice.ordering
#check AncientKRF.TwoPlanes.PlaneOrder.parallel
#print axioms AncientKRF.TwoPlanes.PlaneOrder.parallel
#print axioms AncientKRF.TwoPlanes.PlaneOrder.jacobi
#print axioms AncientKRF.TwoPlanes.TangentReflection.exp_commutes
#print axioms AncientKRF.TwoPlanes.TangentReflection.transverse_speed
#print axioms AncientKRF.TwoPlanes.TangentReflection.exp_length
#check AncientKRF.TwoPlanes.TangentReflection.exp_product
#print axioms AncientKRF.TwoPlanes.TangentReflection.exp_product
#print axioms AncientKRF.TwoPlanes.TangentReflection.rectangle
#print axioms AncientKRF.TwoPlanes.TangentReflection.mix_energy
#print axioms AncientKRF.TwoPlanes.TangentReflection.mix_dist
#print axioms AncientKRF.TwoPlanes.TangentReflection.mix_diagonal
#print axioms AncientKRF.TwoPlanes.TangentReflection.mix_center
#print axioms AncientKRF.TwoPlanes.TangentReflection.localMix_law
#print axioms AncientKRF.Rectangles.Slide.rebase
#print axioms AncientKRF.Rectangles.Corner.extend
#print axioms AncientKRF.Continuation.UniformExtension.global
#print axioms AncientKRF.Continuation.UniformExtension.along
#print axioms AncientKRF.TwoPlanes.TangentReflection.Adapted.global
#print axioms AncientKRF.Rectangles.Rigid.rectangle
#check AncientKRF.TwoPlanes.TangentReflection.global_product
#print axioms AncientKRF.TwoPlanes.TangentReflection.global_product
#print axioms AncientKRF.TwoPlanes.ProductSlice.metric_product
#check AncientKRF.AncientFlow.KappaSolution.metric_product_four
#print axioms AncientKRF.AncientFlow.KappaSolution.metric_product_four
#print axioms AncientKRF.Rectangles.LeafChart.manifold
#print axioms AncientKRF.Rectangles.RectangleLaw.equiv
#print axioms AncientKRF.TwoPlanes.PlaneOrder.project_frame
#print axioms AncientKRF.TwoPlanes.TangentReflection.MetricProduct.chart
#print axioms AncientKRF.TwoPlanes.TangentReflection.MetricProduct.diffeomorphism
#print axioms AncientKRF.TwoPlanes.TangentReflection.MetricProduct.fixed_blocks
#print axioms AncientKRF.Factor.split_rotation
#print axioms AncientKRF.TwoPlanes.PlaneOrder.MetricProduct.complex_product
#print axioms AncientKRF.AncientFlow.KappaSolution.endingAt
#check AncientKRF.AncientFlow.KappaSolution.surface_factors_four
#print axioms AncientKRF.AncientFlow.KappaSolution.surface_factors_four
#print axioms AncientKRF.Factor.surface_pinched
#print axioms AncientKRF.Factor.surface_nc
#print axioms AncientKRF.SurfaceFactors.kappa
#check AncientKRF.AncientFlow.KappaSolution.kappa_surfaces_four
#print axioms AncientKRF.AncientFlow.KappaSolution.kappa_surfaces_four
#print axioms AncientKRF.CompactSurface.round
#print axioms AncientKRF.SurfaceFactors.zero_gradient
#check AncientKRF.AncientFlow.KappaSolution.round_pair_past_four
#print axioms AncientKRF.AncientFlow.KappaSolution.round_pair_past_four
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_product_four
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_product_four
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_zero_section_four
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_zero_section_four
#print axioms AncientKRF.AncientFlow.KappaSolution.positive_of_failure_four
#check AncientKRF.AncientFlow.KappaSolution.rank_four_positive
#print axioms AncientKRF.AncientFlow.KappaSolution.rank_four_positive
#print axioms AncientKRF.KahlerIdentities.ext_of_hol
#print axioms AncientKRF.KahlerIdentities.hol_reaction_le
#print axioms AncientKRF.TwoPlanes.Einstein.static
#print axioms AncientKRF.TwoPlanes.hol_max
#print axioms AncientKRF.TwoPlanes.hol_lap
#check AncientKRF.TwoPlanes.Einstein.hol_constant
#print axioms AncientKRF.TwoPlanes.Einstein.hol_constant
#print axioms AncientKRF.TwoPlanes.ConstantHol.curvature
#print axioms AncientKRF.TwoPlanes.ConstantHol.parallel
#print axioms AncientKRF.AncientFlow.KappaSolution.constantHol_four
#check AncientKRF.AncientFlow.KappaSolution.parallel_of_einstein_four
#print axioms AncientKRF.AncientFlow.KappaSolution.parallel_of_einstein_four
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_einstein_four
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_einstein_four
#print axioms AncientKRF.TwoPlanes.dRic_closed
#print axioms AncientKRF.TwoPlanes.ricci_hessian
#print axioms AncientKRF.TwoPlanes.Adapted.ricci_max_inequality
#check AncientKRF.TwoPlanes.einstein_of_scalar
#print axioms AncientKRF.TwoPlanes.einstein_of_scalar
#print axioms AncientKRF.AncientFlow.KappaSolution.parallel_iff_scalar_four
#check AncientKRF.AncientFlow.KappaSolution.classification_iff_scalar_four
#print axioms AncientKRF.AncientFlow.KappaSolution.classification_iff_scalar_four
#print axioms AncientKRF.Classification.scalar_constant
#print axioms AncientKRF.AncientFlow.KappaSolution.parallel_of_scalar_rank_lt_six
#check AncientKRF.AncientFlow.KappaSolution.classification_iff_scalar_rank_lt_six
#print axioms AncientKRF.AncientFlow.KappaSolution.classification_iff_scalar_rank_lt_six
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_null_section_rank_lt_six
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_null_section_rank_lt_six
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_null_bisec_rank_lt_six
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_null_bisec_rank_lt_six
#print axioms AncientKRF.TwoPlanes.trace_ricci_hessian
#check AncientKRF.TwoPlanes.ricci_time
#print axioms AncientKRF.TwoPlanes.ricci_time
#check AncientKRF.TwoPlanes.affine_metric_of_scalar
#print axioms AncientKRF.TwoPlanes.affine_metric_of_scalar
#print axioms AncientKRF.TwoPlanes.ricci_paired
#print axioms AncientKRF.TwoPlanes.ricci_norm_time
#print axioms AncientKRF.TwoPlanes.density_paired
#check AncientKRF.TwoPlanes.density_time_div
#print axioms AncientKRF.TwoPlanes.density_time_div
#print axioms AncientKRF.TwoPlanes.density_joint
#print axioms AncientKRF.TwoPlanes.total_scalar_time
#check AncientKRF.TwoPlanes.integrated_density_constant
#print axioms AncientKRF.TwoPlanes.integrated_density_constant
#check AncientKRF.TwoPlanes.volume_polynomial
#print axioms AncientKRF.TwoPlanes.volume_polynomial
#print axioms AncientKRF.TwoPlanes.discriminant_conserved
#print axioms AncientKRF.AncientFlow.KappaSolution.compact_density_pos_four
#print axioms AncientKRF.AncientFlow.KappaSolution.integrated_density_pos_four
#check AncientKRF.AncientFlow.KappaSolution.volume_growth_four
#print axioms AncientKRF.AncientFlow.KappaSolution.volume_growth_four
#check AncientKRF.AncientFlow.KappaSolution.mean_limit_four
#print axioms AncientKRF.AncientFlow.KappaSolution.mean_limit_four
#print axioms AncientKRF.TwoPlanes.turnField_d1
#print axioms AncientKRF.TwoPlanes.third_diff
#print axioms AncientKRF.TwoPlanes.turn_hess_div
#print axioms AncientKRF.TwoPlanes.turnFlux_div
#print axioms AncientKRF.TwoPlanes.hess_energy
#print axioms AncientKRF.TwoPlanes.primitiveRic_square
#print axioms AncientKRF.TwoPlanes.primitive_identity
#check AncientKRF.TwoPlanes.primitive_integral
#print axioms AncientKRF.TwoPlanes.primitive_integral
#print axioms AncientKRF.TwoPlanes.scalar_poisson
#print axioms AncientKRF.TwoPlanes.primitive_zero_iff
#print axioms AncientKRF.TwoPlanes.RicciPotential.trace
#check AncientKRF.TwoPlanes.discriminant_identity
#print axioms AncientKRF.TwoPlanes.discriminant_identity
#check AncientKRF.TwoPlanes.hodge_index
#print axioms AncientKRF.TwoPlanes.hodge_index
#check AncientKRF.TwoPlanes.discriminant_zero_iff
#print axioms AncientKRF.TwoPlanes.discriminant_zero_iff
#print axioms AncientKRF.TwoPlanes.RicciPotential.total
#print axioms AncientKRF.TwoPlanes.RicciPotential.discriminant
#check AncientKRF.TwoPlanes.soliton_integrals
#print axioms AncientKRF.TwoPlanes.soliton_integrals
#print axioms AncientKRF.AncientFlow.KappaSolution.discriminant_four
#print axioms AncientKRF.AncientFlow.KappaSolution.volume_discriminant_four
#check AncientKRF.AncientFlow.KappaSolution.potential_iff_four
#print axioms AncientKRF.AncientFlow.KappaSolution.potential_iff_four
#print axioms AncientKRF.AncientFlow.KappaSolution.integrated_scalar_pos_four
#check AncientKRF.AncientFlow.KappaSolution.volume_roots_four
#print axioms AncientKRF.AncientFlow.KappaSolution.volume_roots_four
#check AncientKRF.AncientFlow.KappaSolution.volume_square_iff_four
#print axioms AncientKRF.AncientFlow.KappaSolution.volume_square_iff_four
#print axioms AncientKRF.TwoPlanes.primitive_trace
#print axioms AncientKRF.TwoPlanes.third_closed
#print axioms AncientKRF.TwoPlanes.primitive_closed
#print axioms AncientKRF.TwoPlanes.form_max
#print axioms AncientKRF.TwoPlanes.form_min_hessian
#print axioms AncientKRF.TwoPlanes.form_max_hessian
#print axioms AncientKRF.TwoPlanes.form_commutator
#print axioms AncientKRF.TwoPlanes.FormClosed.hessian
#check AncientKRF.TwoPlanes.FormClosed.bochner
#print axioms AncientKRF.TwoPlanes.FormClosed.bochner
#print axioms AncientKRF.TwoPlanes.FormClosed.gap
#check AncientKRF.TwoPlanes.FormClosed.vanish
#print axioms AncientKRF.TwoPlanes.FormClosed.vanish
#print axioms AncientKRF.TwoPlanes.potential_of_positive
#check AncientKRF.TwoPlanes.discriminant_of_positive
#print axioms AncientKRF.TwoPlanes.discriminant_of_positive
#print axioms AncientKRF.TwoPlanes.discriminant_of_section
#print axioms AncientKRF.TwoPlanes.RicciPotential.metric_deriv
#check AncientKRF.TwoPlanes.NormalizedSurface.variation
#print axioms AncientKRF.TwoPlanes.NormalizedSurface.variation
#check AncientKRF.AncientFlow.KappaSolution.normalization_four
#print axioms AncientKRF.AncientFlow.KappaSolution.normalization_four
#print axioms AncientKRF.AncientFlow.KappaSolution.product_of_discriminant_four
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_discriminant_four
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_discriminant_four
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_no_potential_four
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_distinct_roots_four
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_distinct_roots_four
#print axioms AncientKRF.AncientFlow.KappaSolution.normalized_of_failure_four
#check AncientKRF.AncientFlow.KappaSolution.rank_four_normalized
#print axioms AncientKRF.AncientFlow.KappaSolution.rank_four_normalized
#print axioms AncientKRF.EntropyRigidity.entropy_cost
#print axioms AncientKRF.EntropyRigidity.le_mu
#print axioms AncientKRF.EntropyRigidity.cost_eq
#print axioms AncientKRF.EntropyRigidity.negative_direction
#print axioms AncientKRF.EntropyRigidity.mu_le_ceiling
#print axioms AncientKRF.EntropyRigidity.mu_lt_ceiling
#print axioms AncientKRF.EntropyRigidity.scalar_of_mu_eq
#print axioms AncientKRF.AncientFlow.mu_mono
#print axioms AncientKRF.TwoPlanes.NormalizedSurface.ceiling_constant
#print axioms AncientKRF.TwoPlanes.NormalizedSurface.entropy_gap
#print axioms AncientKRF.TwoPlanes.NormalizedSurface.classification_of_entropy
#print axioms AncientKRF.EntropyRigidity.runHeat_solution
#print axioms AncientKRF.EntropyRigidity.integral_time
#print axioms AncientKRF.EntropyRigidity.HeatDensity.fisher_cont
#print axioms AncientKRF.EntropyRigidity.HeatDensity.relative_deriv
#print axioms AncientKRF.EntropyRigidity.HeatDensity.fisher_Q
#print axioms AncientKRF.EntropyRigidity.HeatDensity.Q_evolution
#print axioms AncientKRF.EntropyRigidity.HeatDensity.variance
#check AncientKRF.EntropyRigidity.HeatDensity.fisher_deriv
#print axioms AncientKRF.EntropyRigidity.HeatDensity.fisher_deriv
#print axioms AncientKRF.EntropyRigidity.HeatDensity.comparison
#print axioms AncientKRF.EntropyRigidity.runHeat_harnack
#print axioms AncientKRF.EntropyRigidity.runHeat_decay
#check AncientKRF.EntropyRigidity.log_sobolev
#print axioms AncientKRF.EntropyRigidity.log_sobolev
#print axioms AncientKRF.EntropyRigidity.log_sobolev_square
#check AncientKRF.EntropyRigidity.mu_lower
#print axioms AncientKRF.EntropyRigidity.mu_lower
#print axioms AncientKRF.TwoPlanes.NormalizedSurface.mu_lower
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_asymptotic_ricci_four
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_asymptotic_ricci_four
#print axioms AncientKRF.Backward.lower_approximation
#print axioms AncientKRF.Backward.Blowdown.approximate_lower
#check AncientKRF.Backward.Blowdown.classification_of_einstein_four
#print axioms AncientKRF.Backward.Blowdown.classification_of_einstein_four
#print axioms AncientKRF.Backward.Blowdown.scalar_approximation
#print axioms AncientKRF.Backward.Blowdown.classification_iff_scalar_four
#check AncientKRF.Backward.Blowdown.classification_iff_potential_four
#print axioms AncientKRF.Backward.Blowdown.classification_iff_potential_four
#print axioms AncientKRF.AncientFlow.KappaSolution.classification_iff_oscillation_four
#check AncientKRF.AncientFlow.KappaSolution.classification_iff_oscillation_rank_lt_six
#print axioms AncientKRF.AncientFlow.KappaSolution.classification_iff_oscillation_rank_lt_six
#print axioms AncientKRF.AncientFlow.KappaSolution.oscillation_gap_rank_lt_six
#print axioms AncientKRF.Backward.marked_interior
#check AncientKRF.Backward.positive_shrinker_of_failure_four
#print axioms AncientKRF.Backward.positive_shrinker_of_failure_four
#print axioms AncientKRF.Soliton.centered
#print axioms AncientKRF.Soliton.first_moment
#print axioms AncientKRF.Soliton.constant_of_moment
#print axioms AncientKRF.Soliton.first_moment_pos
#print axioms AncientKRF.Soliton.moment_identity
#print axioms AncientKRF.Soliton.weighted_center
#print axioms AncientKRF.Soliton.crosses_middle
#check AncientKRF.Soliton.extrema
#print axioms AncientKRF.Soliton.extrema
#print axioms AncientKRF.Soliton.rotation_killing
#print axioms AncientKRF.Soliton.action_isometry
#print axioms AncientKRF.Soliton.action_fixed
#check AncientKRF.Soliton.Weight.linearization
#print axioms AncientKRF.Soliton.Weight.linearization
#print axioms AncientKRF.Soliton.Weight.period
#print axioms AncientKRF.Soliton.weight_frame
#print axioms AncientKRF.Soliton.WeightFrame.value
#print axioms AncientKRF.Soliton.WeightFrame.trivial_action
#print axioms AncientKRF.Soliton.WeightFrame.nontrivial
#print axioms AncientKRF.Soliton.hessianProduct_eq
#print axioms AncientKRF.Soliton.scalar_gradient_pair
#print axioms AncientKRF.Soliton.scalar_lap
#print axioms AncientKRF.Soliton.scalar_gradient_square
#print axioms AncientKRF.Soliton.Along.coeffA_derivative
#print axioms AncientKRF.Soliton.Along.coeffB_derivative
#print axioms AncientKRF.Soliton.residue_pointwise
#print axioms AncientKRF.Soliton.residue_integral
#check AncientKRF.Soliton.localization
#print axioms AncientKRF.Soliton.localization
#print axioms AncientKRF.Soliton.cubic_integral
#print axioms AncientKRF.Soliton.cubic_positive
#print axioms AncientKRF.Soliton.localTerm_regular
#print axioms AncientKRF.Soliton.regular_part
#check AncientKRF.Soliton.concentration
#print axioms AncientKRF.Soliton.concentration
#check AncientKRF.Soliton.regular_test
#print axioms AncientKRF.Soliton.regular_test
#print axioms AncientKRF.Backward.Blowdown.classification_of_moment_four
#print axioms AncientKRF.Backward.Blowdown.classification_iff_moment_four
#print axioms AncientKRF.Backward.Blowdown.local_moment_four
#check AncientKRF.Backward.Blowdown.classification_iff_local_moment_four
#print axioms AncientKRF.Backward.Blowdown.classification_iff_local_moment_four
#print axioms AncientKRF.Soliton.critical_iff_fixed
#print axioms AncientKRF.Soliton.critical_path
#print axioms AncientKRF.Soliton.fixed_vector_iff
#print axioms AncientKRF.Soliton.linear_chart
#print axioms AncientKRF.Soliton.LinearChart.fixed_iff
#print axioms AncientKRF.Soliton.critical_neighborhood
#print axioms AncientKRF.Soliton.critical_compact
#check AncientKRF.Soliton.critical_values_finite
#print axioms AncientKRF.Soliton.critical_values_finite
#print axioms AncientKRF.Soliton.Weight.orthogonal
#print axioms AncientKRF.Soliton.WeightFrame.zero_iff
#print axioms AncientKRF.Soliton.WeightFrame.isolated_iff
#check AncientKRF.Soliton.isolated_finite
#print axioms AncientKRF.Soliton.isolated_finite
#print axioms AncientKRF.Soliton.isolated_iff_product
#print axioms AncientKRF.Soliton.finite_nondegenerate
#print axioms AncientKRF.Soliton.isolated_at_middle
#print axioms AncientKRF.Soliton.WeightFrame.adapted
#print axioms AncientKRF.Soliton.AdaptedFrame.square
#print axioms AncientKRF.Soliton.AdaptedFrame.component_deriv
#print axioms AncientKRF.Soliton.AdaptedFrame.components_local
#print axioms AncientKRF.Soliton.AdaptedFrame.eigen_derivative
#check AncientKRF.Soliton.WeightFrame.gradient_chart
#print axioms AncientKRF.Soliton.WeightFrame.gradient_chart
#print axioms AncientKRF.Soliton.rateMap_det
#print axioms AncientKRF.Soliton.GradientChart.density
#print axioms AncientKRF.Soliton.radialMass_pos
#print axioms AncientKRF.Soliton.radial_scale
#print axioms AncientKRF.Soliton.radial_limit
#print axioms AncientKRF.Soliton.numerator_zero
#print axioms AncientKRF.Soliton.localTerm_radial
#print axioms AncientKRF.Soliton.residueMass_pos
#print axioms AncientKRF.Soliton.GradientChart.limit
#print axioms AncientKRF.Soliton.chart_change
#check AncientKRF.Soliton.WeightFrame.local_contribution
#print axioms AncientKRF.Soliton.WeightFrame.local_contribution
#print axioms AncientKRF.Soliton.nondegenerate_limit
#print axioms AncientKRF.Soliton.finite_contribution
#check AncientKRF.Soliton.residue_sum
#print axioms AncientKRF.Soliton.residue_sum
#check AncientKRF.Soliton.residue_remainder
#print axioms AncientKRF.Soliton.residue_remainder
#print axioms AncientKRF.Soliton.critical_list
#print axioms AncientKRF.Soliton.IsCriticalList.constant_test
#print axioms AncientKRF.Soliton.IsCriticalList.linear_test
#print axioms AncientKRF.Soliton.IsCriticalList.cubic_test
#print axioms AncientKRF.Soliton.IsCriticalList.square_positive
#print axioms AncientKRF.Soliton.IsCriticalList.cubic_positive
#print axioms AncientKRF.Soliton.IsCriticalList.cubic_obstruction
#check AncientKRF.Soliton.IsCriticalList.three_levels
#print axioms AncientKRF.Soliton.IsCriticalList.three_levels
#print axioms AncientKRF.Soliton.Weight.angle_of_identity
#print axioms AncientKRF.Soliton.WeightFrame.period_of_speed
#print axioms AncientKRF.Soliton.EqualSpeeds.period
#print axioms AncientKRF.Soliton.unequal_speeds
#print axioms AncientKRF.Soliton.constant_of_equal_speeds
#check AncientKRF.Soliton.different_weights
#print axioms AncientKRF.Soliton.different_weights
#check AncientKRF.Backward.Blowdown.classification_iff_equal_speeds_four
#print axioms AncientKRF.Backward.Blowdown.classification_iff_equal_speeds_four
#check AncientKRF.Backward.Blowdown.asymmetric_of_failure_four
#print axioms AncientKRF.Backward.Blowdown.asymmetric_of_failure_four
#print axioms AncientKRF.Soliton.WeightFrame.unique
#print axioms AncientKRF.Soliton.WeightFrame.speed_bounds
#print axioms AncientKRF.Soliton.WeightFrame.return_iff
#check AncientKRF.Soliton.fastest
#print axioms AncientKRF.Soliton.fastest
#print axioms AncientKRF.Soliton.common_speed
#check AncientKRF.Soliton.CommonSpeed.levels
#print axioms AncientKRF.Soliton.CommonSpeed.levels
#print axioms AncientKRF.Soliton.action_potential
#print axioms AncientKRF.Soliton.action_grad
#print axioms AncientKRF.Soliton.fixed_compact
#print axioms AncientKRF.Soliton.fixed_path
#print axioms AncientKRF.Soliton.fixed_geodesic
#print axioms AncientKRF.Soliton.path_extremum
#check AncientKRF.Soliton.fixed_extremum
#print axioms AncientKRF.Soliton.fixed_extremum
#print axioms AncientKRF.Soliton.Weight.orthogonal_fixed
#print axioms AncientKRF.Soliton.WeightFrame.slow_fixed
#print axioms AncientKRF.Soliton.AtSpeed.isolated
#print axioms AncientKRF.Soliton.slow_neighborhood
#print axioms AncientKRF.Soliton.exclude_slow_part
#check AncientKRF.Soliton.AtSpeed.propagate
#print axioms AncientKRF.Soliton.AtSpeed.propagate
#print axioms AncientKRF.Soliton.AtSpeed.separated
#print axioms AncientKRF.Soliton.Weight.fixed_second
#print axioms AncientKRF.Soliton.Weight.extreme_sign
#print axioms AncientKRF.Soliton.WeightFrame.endpoint_sign
#check AncientKRF.Soliton.AtSpeed.endpoints
#print axioms AncientKRF.Soliton.AtSpeed.endpoints
#check AncientKRF.Soliton.speed_cases
#print axioms AncientKRF.Soliton.speed_cases
#print axioms AncientKRF.Soliton.fixed_parallel
#print axioms AncientKRF.Soliton.Rotates.along
#print axioms AncientKRF.Soliton.nearby_fixed
#print axioms AncientKRF.Soliton.Rotates.component
#print axioms AncientKRF.Soliton.Weight.angle_agree
#print axioms AncientKRF.Soliton.WeightFrame.angle
#print axioms AncientKRF.Soliton.small_turn
#check AncientKRF.Soliton.WeightFrame.turn_gap
#print axioms AncientKRF.Soliton.WeightFrame.turn_gap
#print axioms AncientKRF.Soliton.turn_hessian
#print axioms AncientKRF.Soliton.hess_curvature
#print axioms AncientKRF.Soliton.ParallelSegment.turn
#print axioms AncientKRF.Soliton.grad_perpendicular
#print axioms AncientKRF.Soliton.return_zero
#print axioms AncientKRF.Soliton.grad_radial
#print axioms AncientKRF.Soliton.hess_radial_deriv
#print axioms AncientKRF.Soliton.radial_return
#print axioms AncientKRF.Soliton.transverse_drop
#print axioms AncientKRF.Soliton.WeightFrame.turn_split
#print axioms AncientKRF.Soliton.fixed_from_time
#print axioms AncientKRF.Soliton.weight_opposite
#print axioms AncientKRF.Soliton.return_weights
#check AncientKRF.Soliton.WeightPair.follow
#print axioms AncientKRF.Soliton.WeightPair.follow
#print axioms AncientKRF.Soliton.WeightPair.faster
#print axioms AncientKRF.Soliton.WeightPair.maximal_sign
#check AncientKRF.Soliton.definite_endpoints
#print axioms AncientKRF.Soliton.definite_endpoints
#print axioms AncientKRF.Soliton.NoPass.no_barrier
#print axioms AncientKRF.Soliton.NoPass.global_min
#print axioms AncientKRF.Soliton.NoPass.unique_min
#print axioms AncientKRF.Soliton.line_decrease
#print axioms AncientKRF.Soliton.line_increase
#print axioms AncientKRF.Soliton.regular_descent
#print axioms AncientKRF.Soliton.paired_descent
#print axioms AncientKRF.Soliton.RadialChart.second
#print axioms AncientKRF.Soliton.RadialChart.downhill
#print axioms AncientKRF.Soliton.minimum_projection
#print axioms AncientKRF.Soliton.WeightFrame.projection
#print axioms AncientKRF.Soliton.RadialChart.project_min
#print axioms AncientKRF.Soliton.no_pass_signed
#print axioms AncientKRF.Soliton.WeightPair.global_bound
#check AncientKRF.Soliton.WeightPair.unique_bound
#print axioms AncientKRF.Soliton.WeightPair.unique_bound
#print axioms AncientKRF.Soliton.poles_of_separated
#print axioms AncientKRF.Soliton.Poles.list
#print axioms AncientKRF.Soliton.Poles.saddle_bound
#print axioms AncientKRF.Soliton.Poles.saddle_value
#check AncientKRF.Soliton.no_separated
#print axioms AncientKRF.Soliton.no_separated
#check AncientKRF.Soliton.positive_common_speed
#print axioms AncientKRF.Soliton.positive_common_speed
#print axioms AncientKRF.Soliton.Weight.grad_along
#print axioms AncientKRF.Soliton.Weight.curvature_slot
#print axioms AncientKRF.Soliton.Weight.grad_square_second
#print axioms AncientKRF.Soliton.product_support
#print axioms AncientKRF.Soliton.support_jet
#print axioms AncientKRF.Soliton.product_jet
#print axioms AncientKRF.Soliton.WeightPair.rank_two_projection
#print axioms AncientKRF.Soliton.RadialChart.square_jet
#print axioms AncientKRF.Soliton.RadialChart.minus_jet
#print axioms AncientKRF.Soliton.RadialChart.critical_pair
#print axioms AncientKRF.Soliton.RadialChart.transverse
#print axioms AncientKRF.Soliton.minimum_comparison
#check AncientKRF.Soliton.CommonSpeed.negative_product
#print axioms AncientKRF.Soliton.CommonSpeed.negative_product
#print axioms AncientKRF.Soliton.CriticalData.region
#print axioms AncientKRF.Soliton.CriticalData.remainder_le
#print axioms AncientKRF.Soliton.linear_scale_estimate
#print axioms AncientKRF.Soliton.CriticalData.constant_le
#print axioms AncientKRF.Soliton.CriticalData.test_le
#check AncientKRF.Soliton.CriticalData.linear_zero
#print axioms AncientKRF.Soliton.CriticalData.linear_zero
#print axioms AncientKRF.Soliton.CriticalData.opposite
#check AncientKRF.Soliton.CriticalData.endpoint_obstruction
#print axioms AncientKRF.Soliton.CriticalData.endpoint_obstruction
#print axioms AncientKRF.Soliton.CriticalData.residue_tests
#print axioms AncientKRF.Soliton.CriticalData.only_positive
#check AncientKRF.Soliton.CriticalData.no_common_speed
#print axioms AncientKRF.Soliton.CriticalData.no_common_speed
#check AncientKRF.Soliton.positive_shrinker_constant_four
#print axioms AncientKRF.Soliton.positive_shrinker_constant_four
#print axioms AncientKRF.Backward.classified_four
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_four
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_four
#print axioms AncientKRF.Product.RicciFactor.symmetric_four
#check AncientKRF.AncientFlow.KappaSolution.classification_or_large
#print axioms AncientKRF.AncientFlow.KappaSolution.classification_or_large
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_rank_lt_six
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_rank_lt_six
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_low_dim
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_low_dim
#print axioms AncientKRF.Factor.factor_nc
#print axioms AncientKRF.Factor.product_pinched
#print axioms AncientKRF.Factor.parallel_product
#print axioms AncientKRF.Factor.kappa_of_pinching
#check AncientKRF.AncientFlow.KappaSolution.compact_split_before
#print axioms AncientKRF.AncientFlow.KappaSolution.compact_split_before
#print axioms AncientKRF.AncientFlow.KappaSolution.classification_of_compact_split
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_small_factors
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_small_factors
#print axioms AncientKRF.Factor.rotation_commutes
#check AncientKRF.Factor.holomorphic_of_positive
#print axioms AncientKRF.Factor.holomorphic_of_positive
#print axioms AncientKRF.AncientFlow.KappaSolution.no_compact_split
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_split_six
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_split_six
#check AncientKRF.CompactFailure.minimal
#print axioms AncientKRF.CompactFailure.minimal
#print axioms AncientKRF.TwoPlanes.form_spectrum
#print axioms AncientKRF.TwoPlanes.form_trace_second
#print axioms AncientKRF.TwoPlanes.FormClosed.rough_diagonal
#check AncientKRF.TwoPlanes.FormClosed.rough_identity
#print axioms AncientKRF.TwoPlanes.FormClosed.rough_identity
#print axioms AncientKRF.TwoPlanes.FormClosed.norm_identity
#check AncientKRF.TwoPlanes.FormClosed.parallel
#print axioms AncientKRF.TwoPlanes.FormClosed.parallel
#print axioms AncientKRF.TwoPlanes.parallel_primitive
#check AncientKRF.TwoPlanes.parallel_representative
#print axioms AncientKRF.TwoPlanes.parallel_representative
#check AncientKRF.TwoPlanes.parallel_ricci_of_constant_scalar
#print axioms AncientKRF.TwoPlanes.parallel_ricci_of_constant_scalar
#print axioms AncientKRF.TwoPlanes.ParallelForm.reflect_inner
#print axioms AncientKRF.TwoPlanes.ParallelForm.radial_zero
#print axioms AncientKRF.TwoPlanes.ParallelForm.transport_frame
#print axioms AncientKRF.TwoPlanes.ParallelForm.jacobi
#print axioms AncientKRF.TwoPlanes.ParallelForm.complementary_ranks
#check AncientKRF.TwoPlanes.parallel_alternative
#print axioms AncientKRF.TwoPlanes.parallel_alternative
#check AncientKRF.TwoPlanes.TangentReflection.splitting
#print axioms AncientKRF.TwoPlanes.TangentReflection.splitting
#print axioms AncientKRF.NoCompactSplit.scalar_form
#check AncientKRF.NoCompactSplit.mean_potential
#print axioms AncientKRF.NoCompactSplit.mean_potential
#print axioms AncientKRF.NoCompactSplit.einstein
#print axioms AncientKRF.TwoPlanes.primitive_identity_general
#print axioms AncientKRF.TwoPlanes.RicciPotential.density_eq
#check AncientKRF.AncientFlow.KappaSolution.normalized_mean
#print axioms AncientKRF.AncientFlow.KappaSolution.normalized_mean
#print axioms AncientKRF.TwoPlanes.NormalizedMean.variation
#print axioms AncientKRF.TwoPlanes.NormalizedMean.ceiling_constant
#check AncientKRF.TwoPlanes.NormalizedMean.scalar_constant
#print axioms AncientKRF.TwoPlanes.NormalizedMean.scalar_constant
#check AncientKRF.Backward.Blowdown.einstein_past_of_constant
#print axioms AncientKRF.Backward.Blowdown.einstein_past_of_constant
#print axioms AncientKRF.Symmetry.ParallelCurvature.scalar_constant
#print axioms AncientKRF.Backward.soliton_failure
#check AncientKRF.CompactFailure.minimal_soliton
#print axioms AncientKRF.CompactFailure.minimal_soliton
#check AncientKRF.compact_failure_iff_soliton
#print axioms AncientKRF.compact_failure_iff_soliton
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_no_potential_six
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_no_potential_six
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_scalar_non_einstein_six
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_scalar_non_einstein_six
#print axioms AncientKRF.KahlerIdentities.hol_zero_of_trace
#print axioms AncientKRF.TwoPlanes.hol_reaction_sum
#print axioms AncientKRF.TwoPlanes.MaxLine.transverse
#print axioms AncientKRF.TwoPlanes.MaxLine.saturated
#check AncientKRF.TwoPlanes.MaxLine.transverse_structure
#print axioms AncientKRF.TwoPlanes.MaxLine.transverse_structure
#print axioms AncientKRF.TwoPlanes.Einstein.hol_upper_rigid
#check AncientKRF.TwoPlanes.Einstein.hol_rigid_of_one_line
#print axioms AncientKRF.TwoPlanes.Einstein.hol_rigid_of_one_line
#check AncientKRF.TwoPlanes.Einstein.null_of_nonparallel
#print axioms AncientKRF.TwoPlanes.Einstein.null_of_nonparallel
#check AncientKRF.TwoPlanes.Einstein.hol_constant_general
#print axioms AncientKRF.TwoPlanes.Einstein.hol_constant_general
#print axioms AncientKRF.TwoPlanes.OrthogonalPositiveAt.einstein
#print axioms AncientKRF.AncientFlow.KappaSolution.constantHol_of_scalar
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_scalar_orthogonal
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_scalar_orthogonal
#print axioms AncientKRF.TwoPlanes.LineContact.laplacian
#print axioms AncientKRF.TwoPlanes.TestContact.derivative
#check AncientKRF.TwoPlanes.Einstein.horizontal_support
#print axioms AncientKRF.TwoPlanes.Einstein.horizontal_support
#print axioms AncientKRF.TwoPlanes.Einstein.horizontal_maximum
#print axioms AncientKRF.TwoPlanes.HorizontalSet.projects
#check AncientKRF.TwoPlanes.Einstein.max_at_each_point
#print axioms AncientKRF.TwoPlanes.Einstein.max_at_each_point
#print axioms AncientKRF.TwoPlanes.Einstein.hol_constant_of_point
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_scalar_point
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_scalar_point
#print axioms AncientKRF.TwoPlanes.HorizontalSet.cone_zero
#print axioms AncientKRF.TwoPlanes.HorizontalSet.support_flat
#check AncientKRF.TwoPlanes.HorizontalSet.support_curve
#print axioms AncientKRF.TwoPlanes.HorizontalSet.support_curve
#print axioms AncientKRF.TwoPlanes.normal_line_form
#print axioms AncientKRF.TwoPlanes.HorizontalSet.support_along
#check AncientKRF.TwoPlanes.HorizontalSet.transport_iff
#print axioms AncientKRF.TwoPlanes.HorizontalSet.transport_iff
#check AncientKRF.TwoPlanes.Einstein.max_family
#print axioms AncientKRF.TwoPlanes.Einstein.max_family
#print axioms AncientKRF.TwoPlanes.TransportedSlots.commutator
#print axioms AncientKRF.TwoPlanes.MaxFamily.three_derivative
#print axioms AncientKRF.TwoPlanes.derivative_identities
#print axioms AncientKRF.TwoPlanes.MaxFamily.null_curvature
#print axioms AncientKRF.TwoPlanes.MaxFamily.two_derivative
#print axioms AncientKRF.TwoPlanes.MaxFamily.two_along
#check AncientKRF.TwoPlanes.MaxFamily.one_derivative
#print axioms AncientKRF.TwoPlanes.MaxFamily.one_derivative
#print axioms AncientKRF.TwoPlanes.MaxFamily.projection_along
#print axioms AncientKRF.TwoPlanes.MaxFamily.projection_parallel
#check AncientKRF.NoCompactSplit.maximal_span
#print axioms AncientKRF.NoCompactSplit.maximal_span
#check AncientKRF.NoCompactSplit.parallel_einstein
#print axioms AncientKRF.NoCompactSplit.parallel_einstein
#print axioms AncientKRF.NoCompactSplit.parallel_scalar
#print axioms AncientKRF.ScalarPast.factors
#print axioms AncientKRF.ScalarPast
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_scalar_past
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_scalar_past
#check AncientKRF.AncientFlow.KappaSolution.classification_iff_scalar_past
#print axioms AncientKRF.AncientFlow.KappaSolution.classification_iff_scalar_past
#check AncientKRF.CompactFailure.minimal_nonconstant
#print axioms AncientKRF.CompactFailure.minimal_nonconstant
#print axioms AncientKRF.Holonomy.Active.unbounded
#print axioms AncientKRF.Holonomy.Active.rank_one
#print axioms AncientKRF.Holonomy.Active.transitive
#check AncientKRF.Holonomy.cubic_vanishes
#print axioms AncientKRF.Holonomy.cubic_vanishes
#print axioms AncientKRF.Holonomy.KahlerJet.vanish
#print axioms AncientKRF.Holonomy.normalPart_bracket
#check AncientKRF.TwoPlanes.parallel_at_of_algebra
#print axioms AncientKRF.TwoPlanes.parallel_at_of_algebra
#print axioms AncientKRF.TwoPlanes.bisection_reaction
#check AncientKRF.TwoPlanes.null_pair
#print axioms AncientKRF.TwoPlanes.null_pair
#print axioms AncientKRF.TwoPlanes.null_pair_equality
#print axioms AncientKRF.TwoPlanes.pair_penalty
#print axioms AncientKRF.KahlerIdentities.scale_pencil
#print axioms AncientKRF.TwoPlanes.PairLower.vertical_bound
#print axioms AncientKRF.KahlerIdentities.shifted_trace
#check AncientKRF.TwoPlanes.VerticalBound.reaction
#print axioms AncientKRF.TwoPlanes.VerticalBound.reaction
#print axioms AncientKRF.TwoPlanes.PairTouch.lower
#print axioms AncientKRF.TwoPlanes.PairTouch.evolution
#print axioms AncientKRF.TwoPlanes.PairTouch.along
#print axioms AncientKRF.TwoPlanes.PairTouch.trace
#check AncientKRF.TwoPlanes.PairTouch.estimate
#print axioms AncientKRF.TwoPlanes.PairTouch.estimate
#print axioms AncientKRF.TwoPlanes.regular_components
#print axioms AncientKRF.TwoPlanes.derivative_family
#print axioms AncientKRF.TwoPlanes.rough_family
#print axioms AncientKRF.TwoPlanes.pairDiff_cont
#print axioms AncientKRF.TwoPlanes.pairCost_cont
#print axioms AncientKRF.TwoPlanes.pairRange_compact
#print axioms AncientKRF.TwoPlanes.parabolic_contact
#print axioms AncientKRF.TwoPlanes.observations_compact
#print axioms AncientKRF.TwoPlanes.peak_derivative
#check AncientKRF.TwoPlanes.null_horizontal
#print axioms AncientKRF.TwoPlanes.null_horizontal
#print axioms AncientKRF.TwoPlanes.horizontal_nullPairs
#print axioms AncientKRF.TwoPlanes.HorizontalPairs.support_compare
#print axioms AncientKRF.TwoPlanes.HorizontalPairs.support_along
#print axioms AncientKRF.TwoPlanes.HorizontalPairs.detect
#print axioms AncientKRF.TwoPlanes.HorizontalPairs.transport
#check AncientKRF.TwoPlanes.null_parallel
#print axioms AncientKRF.TwoPlanes.null_parallel
#print axioms AncientKRF.TwoPlanes.annihilator_turn
#print axioms AncientKRF.TwoPlanes.HorizontalPairs.isometry
#print axioms AncientKRF.TwoPlanes.HorizontalPairs.extend_annihilator
#print axioms AncientKRF.TwoPlanes.HorizontalPairs.commutator
#print axioms AncientKRF.TwoPlanes.NullIsometry.pullback
#print axioms AncientKRF.TwoPlanes.curvature_member
#print axioms AncientKRF.TwoPlanes.HorizontalPairs.derivative_related
#print axioms AncientKRF.TwoPlanes.derivative_member
#check AncientKRF.TwoPlanes.parallel_at_of_irreducible
#print axioms AncientKRF.TwoPlanes.parallel_at_of_irreducible
#print axioms AncientKRF.TwoPlanes.nullBlock_of_invariant
#print axioms AncientKRF.TwoPlanes.NullBlock.commute
#print axioms AncientKRF.TwoPlanes.NullBlock.eq_of_close
#print axioms AncientKRF.TwoPlanes.HorizontalPairs.block_field
#print axioms AncientKRF.TwoPlanes.BlockField.projection_parallel
#check AncientKRF.NoCompactSplit.irreducible
#print axioms AncientKRF.NoCompactSplit.irreducible
#check AncientKRF.NoCompactSplit.parallel_or_positive
#print axioms AncientKRF.NoCompactSplit.parallel_or_positive
#check AncientKRF.CompactFailure.minimal_positive
#print axioms AncientKRF.CompactFailure.minimal_positive
#print axioms AncientKRF.TwoPlanes.soliton_dRic
#check AncientKRF.TwoPlanes.soliton_gradient_ricci
#print axioms AncientKRF.TwoPlanes.soliton_gradient_ricci
#print axioms AncientKRF.TwoPlanes.gradient_ricci_increases
#check AncientKRF.CompactFailure.strict_shrinker
#print axioms AncientKRF.CompactFailure.strict_shrinker
#print axioms AncientKRF.TwoPlanes.soliton_extreme_critical
#check AncientKRF.TwoPlanes.weight_hessian
#print axioms AncientKRF.TwoPlanes.weight_hessian
#print axioms AncientKRF.TwoPlanes.min_ricci_weights
#print axioms AncientKRF.Soliton.WeightSign.projector
#print axioms AncientKRF.Soliton.no_pass_strict
#print axioms AncientKRF.Soliton.WeightSign.global_min
#check AncientKRF.Soliton.ricci_max_potential
#print axioms AncientKRF.Soliton.ricci_max_potential
#check AncientKRF.Soliton.ricci_min_potential
#print axioms AncientKRF.Soliton.ricci_min_potential
#print axioms AncientKRF.Soliton.weight_endpoints
#print axioms AncientKRF.Soliton.Weight.both_signs
#print axioms AncientKRF.Soliton.balanced_weights
#check AncientKRF.Soliton.strict_ricci_bounds
#print axioms AncientKRF.Soliton.strict_ricci_bounds
#print axioms AncientKRF.Soliton.WeightBound.two_levels
#print axioms AncientKRF.Soliton.StrictShrinker.fast_slice
#check AncientKRF.CompactFailure.fast_slice
#print axioms AncientKRF.CompactFailure.fast_slice
#print axioms AncientKRF.Frankel.Closest.index_nonneg
#print axioms AncientKRF.Frankel.Closest.dimension
#check AncientKRF.Soliton.criticalLevel_dimension
#print axioms AncientKRF.Soliton.criticalLevel_dimension
#print axioms AncientKRF.Soliton.even_weightSpace
#print axioms AncientKRF.Soliton.weight_trace_two
#check AncientKRF.Soliton.WeightBound.periodic_gap
#print axioms AncientKRF.Soliton.WeightBound.periodic_gap
#print axioms AncientKRF.Soliton.WeightBound.gradient_slope
#check AncientKRF.Soliton.FastSlice.two_levels
#print axioms AncientKRF.Soliton.FastSlice.two_levels
#print axioms AncientKRF.Soliton.endPole_zero
#print axioms AncientKRF.Soliton.EndEstimate.compare
#print axioms AncientKRF.Soliton.EndEstimate.volume
#check AncientKRF.Soliton.TwoLevels.endpoint_volume
#print axioms AncientKRF.Soliton.TwoLevels.endpoint_volume
#print axioms AncientKRF.Soliton.endPoly_top
#print axioms AncientKRF.Soliton.TwoLevels.positive_test
#print axioms AncientKRF.Soliton.EndEstimate.trim_integral
#check AncientKRF.Soliton.TwoLevels.regular_test
#print axioms AncientKRF.Soliton.TwoLevels.regular_test
#print axioms AncientKRF.Soliton.Newton.variation_rule
#print axioms AncientKRF.Soliton.Newton.TraceLaw.top
#print axioms AncientKRF.Soliton.paired_spectrum
#print axioms AncientKRF.Soliton.Newton.transform_top
#print axioms AncientKRF.Soliton.Newton.transform_variation
#print axioms AncientKRF.Soliton.Newton.cov_shift_closed
#check AncientKRF.Soliton.Newton.contraction_zero
#print axioms AncientKRF.Soliton.Newton.contraction_zero
#print axioms AncientKRF.Soliton.Newton.div_flux
#print axioms AncientKRF.Soliton.Newton.square_flux
#print axioms AncientKRF.Soliton.Newton.multiplier_smooth
#check AncientKRF.Soliton.Newton.div_testField
#print axioms AncientKRF.Soliton.Newton.div_testField
#print axioms AncientKRF.Soliton.Newton.integral_term_zero
#check AncientKRF.Soliton.StrictShrinker.regular_moment
#print axioms AncientKRF.Soliton.StrictShrinker.regular_moment
#check AncientKRF.Soliton.FastSlice.nontrivial
#print axioms AncientKRF.Soliton.FastSlice.nontrivial
#print axioms AncientKRF.Soliton.FastSlice.slower
#print axioms AncientKRF.Soliton.Weight.match_component
#print axioms AncientKRF.Soliton.FastSlice.complement
#print axioms AncientKRF.Soliton.FastSlice.mixed
#check AncientKRF.CompactFailure.mixed_speeds
#print axioms AncientKRF.CompactFailure.mixed_speeds
#print axioms AncientKRF.Soliton.RotatingFrame.component
#print axioms AncientKRF.Soliton.match_coordinates
#check AncientKRF.Soliton.weight_matching
#print axioms AncientKRF.Soliton.weight_matching
#print axioms AncientKRF.Soliton.weight_count
#print axioms AncientKRF.Soliton.phase_trace
#check AncientKRF.Soliton.FastSlice.trace_gap
#print axioms AncientKRF.Soliton.FastSlice.trace_gap
#print axioms AncientKRF.Soliton.turns_iff
#print axioms AncientKRF.Soliton.compact_spinSet
#print axioms AncientKRF.Soliton.second_rise
#print axioms AncientKRF.Soliton.ricci_jet
#print axioms AncientKRF.Soliton.turns.transport
#print axioms AncientKRF.Soliton.improving.along
#print axioms AncientKRF.Soliton.improving.step
#print axioms AncientKRF.Soliton.spin_max
#print axioms AncientKRF.Soliton.spin_peak
#print axioms AncientKRF.Soliton.turns.select
#check AncientKRF.Soliton.Weight.follow_phase
#print axioms AncientKRF.Soliton.Weight.follow_phase
#check AncientKRF.Soliton.WeightBound.critical_width
#print axioms AncientKRF.Soliton.WeightBound.critical_width
#check AncientKRF.Soliton.WeightBound.saturated
#print axioms AncientKRF.Soliton.WeightBound.saturated
#print axioms AncientKRF.Soliton.fixed_max_deriv
#check AncientKRF.Soliton.FastSlice.kernel_point
#print axioms AncientKRF.Soliton.FastSlice.kernel_point
#print axioms AncientKRF.Soliton.uniform_quadratic_rise
#print axioms AncientKRF.Soliton.compact_signed
#print axioms AncientKRF.Soliton.stationary_combination
#print axioms AncientKRF.Soliton.signed_rise
#print axioms AncientKRF.Soliton.SignedFrame.along
#print axioms AncientKRF.Soliton.SignedFrame.move
#check AncientKRF.Soliton.SignedFrame.endpoint
#print axioms AncientKRF.Soliton.SignedFrame.endpoint
#print axioms AncientKRF.Soliton.inertia_overlap
#print axioms AncientKRF.Soliton.metric_basis
#print axioms AncientKRF.Soliton.opposite_frames
#print axioms AncientKRF.Soliton.FastSlice.endpoint_shift
#print axioms AncientKRF.Soliton.SignedFrame.shift_independent
#print axioms AncientKRF.Soliton.FastSlice.frame_rank
#print axioms AncientKRF.Soliton.return_rank
#print axioms AncientKRF.Soliton.FastSlice.pair_rank
#check AncientKRF.Soliton.FastSlice.rank_gap
#print axioms AncientKRF.Soliton.FastSlice.rank_gap
#check AncientKRF.Soliton.FastSlice.oscillation
#print axioms AncientKRF.Soliton.FastSlice.oscillation
#print axioms AncientKRF.Soliton.FastSlice.critical_radius
#print axioms AncientKRF.Soliton.FastSlice.trace_indices
#print axioms AncientKRF.Soliton.EndEstimate.tight
#print axioms AncientKRF.Soliton.EndEstimate.difference
#print axioms AncientKRF.Soliton.EndEstimate.thin
#print axioms AncientKRF.Soliton.EndEstimate.trim_tight
#check AncientKRF.Soliton.FastSlice.trace_estimates
#print axioms AncientKRF.Soliton.FastSlice.trace_estimates
#print axioms AncientKRF.Soliton.trace_test_positive
#print axioms AncientKRF.Soliton.FastSlice.interior_test
#check AncientKRF.Soliton.FastSlice.interior_critical
#print axioms AncientKRF.Soliton.FastSlice.interior_critical
#print axioms AncientKRF.Soliton.weight_toward
#check AncientKRF.Soliton.FastSlice.saddle
#print axioms AncientKRF.Soliton.FastSlice.saddle
#print axioms AncientKRF.Soliton.NoPass.sublevel
#print axioms AncientKRF.Soliton.StrictShrinker.extreme_connected
#print axioms AncientKRF.Soliton.StrictShrinker.extreme_component
#print axioms AncientKRF.Soliton.FastSlice.extreme_matching
#check AncientKRF.Soliton.FastSlice.extreme_rank
#print axioms AncientKRF.Soliton.FastSlice.extreme_rank
#print axioms AncientKRF.Soliton.FastSlice.rebase
#print axioms AncientKRF.Soliton.FastSlice.surplus
#print axioms AncientKRF.Soliton.Newton.Paired.even_sum
#print axioms AncientKRF.Soliton.turn_total
#print axioms AncientKRF.Soliton.StrictShrinker.return_trace
#check AncientKRF.Soliton.StrictShrinker.return_order
#print axioms AncientKRF.Soliton.StrictShrinker.return_order
#check AncientKRF.Soliton.StrictShrinker.weight_step
#print axioms AncientKRF.Soliton.StrictShrinker.weight_step
#print axioms AncientKRF.Soliton.FastSlice.adjacent
#print axioms AncientKRF.Soliton.StrictShrinker.adjacent_order
#check AncientKRF.Soliton.FastSlice.adjacent_weights
#print axioms AncientKRF.Soliton.FastSlice.adjacent_weights
#print axioms AncientKRF.Soliton.uniform_second_rise
#print axioms AncientKRF.Soliton.frameRic_quad
#print axioms AncientKRF.Soliton.improving.quadratic
#print axioms AncientKRF.Soliton.compact_phase
#print axioms AncientKRF.Soliton.PhaseFrame.along
#print axioms AncientKRF.Soliton.PhaseFrame.move
#check AncientKRF.Soliton.PhaseFrame.endpoint
#print axioms AncientKRF.Soliton.PhaseFrame.endpoint
#print axioms AncientKRF.Soliton.supported_card_le
#print axioms AncientKRF.Soliton.lower_image
#print axioms AncientKRF.Soliton.phase_order
#print axioms AncientKRF.Soliton.coordinate_phase
#print axioms AncientKRF.Soliton.PhaseFrame.strict
#check AncientKRF.Soliton.PhaseFrame.match_all
#print axioms AncientKRF.Soliton.PhaseFrame.match_all
#check AncientKRF.Soliton.StrictShrinker.spectrum_step
#print axioms AncientKRF.Soliton.StrictShrinker.spectrum_step
#print axioms AncientKRF.Soliton.StrictShrinker.spectrum_gap
#check AncientKRF.Soliton.StrictShrinker.large_step
#print axioms AncientKRF.Soliton.StrictShrinker.large_step
#check AncientKRF.Soliton.FastSlice.critical_bounds
#print axioms AncientKRF.Soliton.FastSlice.critical_bounds
#print axioms AncientKRF.Soliton.matched_trace
#print axioms AncientKRF.Soliton.translated_index
#print axioms AncientKRF.Soliton.lifted_square
#print axioms AncientKRF.Soliton.lifted_bound
#print axioms AncientKRF.Soliton.hess_pair_at
#print axioms AncientKRF.Soliton.drift_deriv_center
#print axioms AncientKRF.Soliton.drift_deriv
#print axioms AncientKRF.Soliton.drift_negative
#print axioms AncientKRF.Soliton.uniform_second_slope
#print axioms AncientKRF.Soliton.moving_ricci_deriv
#print axioms AncientKRF.Soliton.critical_slope_frame
#check AncientKRF.Soliton.critical_directions
#print axioms AncientKRF.Soliton.critical_directions
#print axioms AncientKRF.Soliton.compact_reduced
#print axioms AncientKRF.Soliton.reduced_family
#print axioms AncientKRF.Soliton.ReducedFrame.strengthen
#print axioms AncientKRF.Soliton.fixed_source
#print axioms AncientKRF.Soliton.velocity_return
#print axioms AncientKRF.Soliton.drift_nonzero
#print axioms AncientKRF.Soliton.driftSpace_negative
#print axioms AncientKRF.Soliton.initial_negative
#check AncientKRF.Soliton.initial_frame
#print axioms AncientKRF.Soliton.initial_frame
#print axioms AncientKRF.Soliton.uniform_bilinear_drop
#print axioms AncientKRF.Soliton.lifted_equal
#print axioms AncientKRF.Soliton.drift_norm_deriv
#print axioms AncientKRF.Soliton.lifted_deriv
#print axioms AncientKRF.Soliton.metric_square_bound
#print axioms AncientKRF.Soliton.margin_sign
#print axioms AncientKRF.Soliton.PhaseFrame.advance
#print axioms AncientKRF.Soliton.PhaseFrame.launch
#print axioms AncientKRF.Soliton.liftCoeff_eq
#print axioms AncientKRF.Soliton.driftMap_apply
#check AncientKRF.Soliton.lifted_drop
#print axioms AncientKRF.Soliton.lifted_drop
#print axioms AncientKRF.Soliton.liftedQ_apply
#print axioms AncientKRF.Soliton.reduced_of_lifted
#print axioms AncientKRF.Soliton.regular_negative
#print axioms AncientKRF.Soliton.regular_frame
#print axioms AncientKRF.Soliton.ReducedFrame.negative
#check AncientKRF.Soliton.ReducedFrame.index
#print axioms AncientKRF.Soliton.ReducedFrame.index
#print axioms AncientKRF.Soliton.PhaseFrame.regular
#check AncientKRF.Soliton.PhaseFrame.common_critical
#print axioms AncientKRF.Soliton.PhaseFrame.common_critical
#check AncientKRF.Soliton.StrictShrinker.index_step
#print axioms AncientKRF.Soliton.StrictShrinker.index_step
#print axioms AncientKRF.Soliton.StrictShrinker.strict_gap
#check AncientKRF.Soliton.StrictShrinker.sharp_step
#print axioms AncientKRF.Soliton.StrictShrinker.sharp_step
#check AncientKRF.Soliton.FastSlice.sharp_bounds
#print axioms AncientKRF.Soliton.FastSlice.sharp_bounds
#print axioms AncientKRF.Soliton.matched_end_sign
#print axioms AncientKRF.Soliton.matched_end_card
#print axioms AncientKRF.Soliton.Weight.in_basis
#print axioms AncientKRF.Soliton.signed_extreme
#check AncientKRF.Soliton.FastSlice.end_step
#print axioms AncientKRF.Soliton.FastSlice.end_step
#print axioms AncientKRF.Soliton.matched_trace_bound
#check AncientKRF.Soliton.FastSlice.end_direction
#print axioms AncientKRF.Soliton.FastSlice.end_direction
#print axioms AncientKRF.Soliton.three_ranks
#print axioms AncientKRF.Soliton.FastSlice.saddle_ranks
#check AncientKRF.Soliton.FastSlice.three_level_bound
#print axioms AncientKRF.Soliton.FastSlice.three_level_bound
#print axioms AncientKRF.Soliton.Newton.fieldOnGrad_critical
#print axioms AncientKRF.Soliton.Newton.shift_symm
#print axioms AncientKRF.Soliton.Newton.gradient_square_field
#print axioms AncientKRF.Soliton.Newton.square_hess_critical
#print axioms AncientKRF.Soliton.square_critical
#print axioms AncientKRF.Soliton.square_projector
#print axioms AncientKRF.Soliton.signed_control
#check AncientKRF.Soliton.critical_control
#print axioms AncientKRF.Soliton.critical_control
#print axioms AncientKRF.Soliton.Newton.approx_action
#print axioms AncientKRF.Soliton.Newton.approx_commute
#print axioms AncientKRF.Soliton.Newton.div_transverse
#print axioms AncientKRF.Soliton.Newton.approx_bound
#print axioms AncientKRF.Soliton.Newton.transverse_estimate
#print axioms AncientKRF.Soliton.Newton.weight_convergence
#print axioms AncientKRF.Soliton.Newton.transverse_limit
#print axioms AncientKRF.Soliton.Newton.transverse_mono
#check AncientKRF.Soliton.Newton.transverse_uniform
#print axioms AncientKRF.Soliton.Newton.transverse_uniform
#print axioms AncientKRF.Soliton.Newton.div_weighted
#print axioms AncientKRF.Soliton.Newton.pole_deriv
#print axioms AncientKRF.Soliton.Newton.inversePower_deriv
#print axioms AncientKRF.Soliton.Newton.compact_local_upper
#print axioms AncientKRF.Soliton.Newton.compact_local_small
#print axioms AncientKRF.Soliton.Newton.pole_estimate
#print axioms AncientKRF.Soliton.Newton.power_bound
#print axioms AncientKRF.Soliton.Newton.separate_value
#print axioms AncientKRF.Soliton.Newton.level_denominator
#check AncientKRF.Soliton.Newton.level_power
#print axioms AncientKRF.Soliton.Newton.level_power
#print axioms AncientKRF.Soliton.Newton.smooth_multiplier_deriv
#print axioms AncientKRF.Soliton.Newton.regular_balance
#print axioms AncientKRF.Soliton.Newton.majorant_limit
#print axioms AncientKRF.Soliton.Newton.regular_integrable
#print axioms AncientKRF.Soliton.Newton.coeff_cont
#print axioms AncientKRF.Soliton.Newton.residue_integrable
#print axioms AncientKRF.Soliton.Newton.regular_integral
#print axioms AncientKRF.Soliton.Newton.residue_scalar
#print axioms AncientKRF.Soliton.Newton.regular_limit
#check AncientKRF.Soliton.Newton.integral_vanishes
#print axioms AncientKRF.Soliton.Newton.integral_vanishes
#print axioms AncientKRF.Soliton.Newton.pole_majorant
#print axioms AncientKRF.Soliton.Newton.SmoothRoot.smooth
#print axioms AncientKRF.Soliton.Newton.SmoothRoot.derivative
#print axioms AncientKRF.Soliton.Newton.SmoothRoot.iter
#print axioms AncientKRF.Soliton.Newton.regular_majorant
#check AncientKRF.Soliton.Newton.critical_majorant
#print axioms AncientKRF.Soliton.Newton.critical_majorant
#check AncientKRF.Soliton.FastSlice.finite_moment
#print axioms AncientKRF.Soliton.FastSlice.finite_moment
#check AncientKRF.Soliton.Newton.root_integral
#print axioms AncientKRF.Soliton.Newton.root_integral
#print axioms AncientKRF.Soliton.Newton.rootsProduct_smooth
#print axioms AncientKRF.Soliton.Newton.rootsProduct_root
#print axioms AncientKRF.Soliton.Newton.linear_iter
#print axioms AncientKRF.Soliton.Newton.rootsProduct_near_top
#print axioms AncientKRF.Soliton.Newton.rootsProduct_top
#check AncientKRF.Soliton.FastSlice.roots_sum
#print axioms AncientKRF.Soliton.FastSlice.roots_sum
#check AncientKRF.Soliton.FastSlice.roots_count
#print axioms AncientKRF.Soliton.FastSlice.roots_count
#print axioms AncientKRF.Soliton.FastSlice.three_roots
#check AncientKRF.Soliton.FastSlice.three_sharp
#print axioms AncientKRF.Soliton.FastSlice.three_sharp
#print axioms AncientKRF.Soliton.three_spectrum
#print axioms AncientKRF.Soliton.three_trace
#check AncientKRF.Soliton.FastSlice.three_saddle
#print axioms AncientKRF.Soliton.FastSlice.three_saddle
#print axioms AncientKRF.Soliton.ThreeSaddle.excess
#print axioms AncientKRF.Soliton.ThreeSaddle.strict
#print axioms AncientKRF.Soliton.FastSlice.trace_gap_top
#print axioms AncientKRF.Soliton.ComplexFixedFrame.along
#print axioms AncientKRF.Soliton.ComplexFixedFrame.component
#print axioms AncientKRF.Soliton.ComplexFixedFrame.subspace
#check AncientKRF.Soliton.fixed_dimension
#print axioms AncientKRF.Soliton.fixed_dimension
#print axioms AncientKRF.Soliton.StrictShrinker.zero_frame
#print axioms AncientKRF.Soliton.StrictShrinker.pair_frame
#print axioms AncientKRF.Soliton.StrictShrinker.fixed_bound
#check AncientKRF.Soliton.FastSlice.interior_rank
#print axioms AncientKRF.Soliton.FastSlice.interior_rank
#print axioms AncientKRF.Soliton.ThreeSaddle.fast_rank
#check AncientKRF.Soliton.ThreeSaddle.jump
#print axioms AncientKRF.Soliton.ThreeSaddle.jump
#print axioms AncientKRF.Soliton.ThreeSaddle.fast_rank_top
#check AncientKRF.Soliton.ThreeSaddle.strict_width
#print axioms AncientKRF.Soliton.ThreeSaddle.strict_width
#print axioms AncientKRF.Soliton.radial_injective
#print axioms AncientKRF.Soliton.RadialChart.lift_images
#print axioms AncientKRF.Soliton.locally_path_fixed
#print axioms AncientKRF.Soliton.RadialChart.fixed_second
#print axioms AncientKRF.Soliton.action_add
#print axioms AncientKRF.Soliton.fixed_multiple
#print axioms AncientKRF.Soliton.RadialChart.fixed_downhill
#print axioms AncientKRF.Soliton.RadialChart.fixed_minimum
#print axioms AncientKRF.Soliton.ReturnSign.projector
#print axioms AncientKRF.Soliton.StrictShrinker.regular_fixed
#print axioms AncientKRF.Soliton.StrictShrinker.no_pass_fixed
#check AncientKRF.Soliton.ReturnSign.bound
#print axioms AncientKRF.Soliton.ReturnSign.bound
#print axioms AncientKRF.Soliton.turn_of_positive
#print axioms AncientKRF.Soliton.matched_single_class
#print axioms AncientKRF.Soliton.StrictShrinker.fixed_count
#print axioms AncientKRF.Soliton.ThreeSaddle.slow_gap
#print axioms AncientKRF.Soliton.ThreeSaddle.top_slow
#print axioms AncientKRF.Soliton.TopSlow.excludes
#check AncientKRF.Soliton.TopSlow.ends
#print axioms AncientKRF.Soliton.TopSlow.ends
#print axioms AncientKRF.Soliton.TopSlow.same
#print axioms AncientKRF.Soliton.StrictShrinker.period_forced
#print axioms AncientKRF.Soliton.StrictShrinker.fixed_pair_bound
#print axioms AncientKRF.Soliton.TopSlow.not_fast
#print axioms AncientKRF.Soliton.TopSlow.lower_turn
#print axioms AncientKRF.Soliton.TopSlow.saddle_links
#print axioms AncientKRF.Soliton.TopSlow.equal_speeds
#print axioms AncientKRF.Soliton.TopSlow.lower_rank
#check AncientKRF.Soliton.TopSlow.balance
#print axioms AncientKRF.Soliton.TopSlow.balance
#print axioms AncientKRF.Soliton.TopSlow.bounds
#print axioms AncientKRF.Soliton.transfer_count
#print axioms AncientKRF.Soliton.TopSlow.ratio
#check AncientKRF.Soliton.TopSlow.triple
#print axioms AncientKRF.Soliton.TopSlow.triple
#print axioms AncientKRF.Soliton.TopSlow.bottom_excess
#print axioms AncientKRF.Soliton.TopSlow.top_excess
#print axioms AncientKRF.Soliton.TopSlow.impossible
#check AncientKRF.Soliton.FastSlice.not_three
#print axioms AncientKRF.Soliton.FastSlice.not_three
#check AncientKRF.Soliton.FastSlice.four_levels
#print axioms AncientKRF.Soliton.FastSlice.four_levels
#check AncientKRF.Soliton.StrictShrinker.four_levels
#print axioms AncientKRF.Soliton.StrictShrinker.four_levels
#check AncientKRF.Soliton.StrictShrinker.fixed_step
#print axioms AncientKRF.Soliton.StrictShrinker.fixed_step
#print axioms AncientKRF.Soliton.StrictShrinker.ordered_fixed
#print axioms AncientKRF.Soliton.StrictShrinker.ordered_bounds
#print axioms AncientKRF.Soliton.FastSlice.shared_gap
#print axioms AncientKRF.Soliton.FastSlice.shared_two_levels
#check AncientKRF.Soliton.FastSlice.ordered_alternative
#print axioms AncientKRF.Soliton.FastSlice.ordered_alternative
#print axioms AncientKRF.Soliton.Localization.gradient_chart
#print axioms AncientKRF.Soliton.Localization.radialMass_pos
#print axioms AncientKRF.Soliton.Localization.radial_limit
#print axioms AncientKRF.Soliton.Newton.TraceLaw.product_sq
#print axioms AncientKRF.Soliton.Localization.GradientChart.density
#print axioms AncientKRF.Soliton.Localization.mass_pos
#print axioms AncientKRF.Soliton.Localization.spectrum_product
#check AncientKRF.Soliton.Localization.local_contribution
#print axioms AncientKRF.Soliton.Localization.local_contribution
#print axioms AncientKRF.Soliton.Localization.finite_contribution
#print axioms AncientKRF.Soliton.Newton.isolated_majorant
#print axioms AncientKRF.Soliton.Newton.majorant_compl
#print axioms AncientKRF.Soliton.Newton.combined_limit
#print axioms AncientKRF.Soliton.Newton.integral_residue
#check AncientKRF.Soliton.FastSlice.localized_moment
#print axioms AncientKRF.Soliton.FastSlice.localized_moment
#print axioms AncientKRF.Soliton.Newton.TraceOn.exceptional
#print axioms AncientKRF.Soliton.StrictShrinker.weight_product
#print axioms AncientKRF.Soliton.StrictShrinker.finite_nondegenerate
#print axioms AncientKRF.Soliton.FastSlice.isolated_extreme
#print axioms AncientKRF.Soliton.Newton.Paired.transfer
#check AncientKRF.Soliton.StrictShrinker.exceptional_bound
#print axioms AncientKRF.Soliton.StrictShrinker.exceptional_bound
#check AncientKRF.Soliton.FastSlice.power_sum
#print axioms AncientKRF.Soliton.FastSlice.power_sum
#print axioms AncientKRF.Soliton.FastSlice.tight_ranks
#print axioms AncientKRF.Soliton.FastSlice.tight_middle
#print axioms AncientKRF.Soliton.StrictShrinker.scaled_end
#print axioms AncientKRF.Soliton.StrictShrinker.scaled_le
#print axioms AncientKRF.Soliton.FastSlice.scaled_middle
#print axioms AncientKRF.Soliton.negative_sum
#print axioms AncientKRF.Soliton.FastSlice.scaled_false
#check AncientKRF.Soliton.FastSlice.extreme_nullity
#print axioms AncientKRF.Soliton.FastSlice.extreme_nullity
#check AncientKRF.Soliton.FastSlice.nullity_six
#print axioms AncientKRF.Soliton.FastSlice.nullity_six
#check AncientKRF.Backward.mass_obstruction
#print axioms AncientKRF.Backward.mass_obstruction
#check AncientKRF.CompactFailure.mass_slice
#print axioms AncientKRF.CompactFailure.mass_slice
#print axioms AncientKRF.Soliton.Localization.radial_ball
#check AncientKRF.Soliton.Localization.mass_value
#print axioms AncientKRF.Soliton.Localization.mass_value
#print axioms AncientKRF.Soliton.weighted_volume
#print axioms AncientKRF.Soliton.affine_volume
#print axioms AncientKRF.Soliton.FastSlice.selected_integral
#print axioms AncientKRF.Soliton.FastSlice.affine_selected
#print axioms AncientKRF.Soliton.Newton.TraceOn.two_weights
#check AncientKRF.Soliton.FastSlice.selected_bound
#print axioms AncientKRF.Soliton.FastSlice.selected_bound
#print axioms AncientKRF.Soliton.FastSlice.selected_strict
#print axioms AncientKRF.Soliton.FastSlice.tight_selection
#print axioms AncientKRF.Soliton.StrictShrinker.two_coeff
#print axioms AncientKRF.Soliton.FastSlice.tight_ratio
#print axioms AncientKRF.Soliton.FastSlice.ratio_lower
#print axioms AncientKRF.Soliton.FastSlice.tight_moment
#check AncientKRF.Soliton.FastSlice.tight_saddle
#print axioms AncientKRF.Soliton.FastSlice.tight_saddle
#print axioms AncientKRF.Soliton.FastSlice.terminal_gap
#print axioms AncientKRF.Soliton.StrictShrinker.terminal_trace
#print axioms AncientKRF.Soliton.ThreeSaddle.left_separation
#print axioms AncientKRF.Soliton.ThreeSaddle.right_separation
#print axioms AncientKRF.Soliton.ThreeSaddle.improved_ratio
#print axioms AncientKRF.Soliton.FastSlice.tight_center
#check AncientKRF.Soliton.FastSlice.tight_capacity
#print axioms AncientKRF.Soliton.FastSlice.tight_capacity
#print axioms AncientKRF.Soliton.gapProduct.lower
#print axioms AncientKRF.Soliton.gapExcess_range
#print axioms AncientKRF.Soliton.gap_real
#check AncientKRF.Soliton.FastSlice.mass_nullity
#print axioms AncientKRF.Soliton.FastSlice.mass_nullity
#print axioms AncientKRF.Soliton.StrictShrinker.fixed_lift
#print axioms AncientKRF.Soliton.StrictShrinker.large_return
#print axioms AncientKRF.Soliton.FastSlice.two_links
#print axioms AncientKRF.Soliton.FastSlice.large_balance
#check AncientKRF.Soliton.FastSlice.large_unique
#print axioms AncientKRF.Soliton.FastSlice.large_unique
#check AncientKRF.Soliton.FastSlice.nullity_at_six
#print axioms AncientKRF.Soliton.FastSlice.nullity_at_six
#print axioms AncientKRF.Soliton.FastSlice.single_exception_six
#print axioms AncientKRF.Soliton.FastSlice.isolated_saddle_six
#check AncientKRF.Soliton.FastSlice.six_selection
#print axioms AncientKRF.Soliton.FastSlice.six_selection
#print axioms AncientKRF.Soliton.StrictShrinker.only_nonreturn
#print axioms AncientKRF.Soliton.FastSlice.simple_fast
#print axioms AncientKRF.Soliton.StrictShrinker.side_cap
#print axioms AncientKRF.Soliton.FastSlice.uniform_slow
#print axioms AncientKRF.Soliton.FastSlice.rank_four_point
#print axioms AncientKRF.Soliton.RankFourPoint.lower_cap
#print axioms AncientKRF.Soliton.RankFourPoint.upper_cap
#check AncientKRF.Soliton.RankFourPoint.separate
#print axioms AncientKRF.Soliton.RankFourPoint.separate
#print axioms AncientKRF.Soliton.StrictShrinker.two_end_level
#check AncientKRF.Soliton.RankFourPoint.balanced_elsewhere
#print axioms AncientKRF.Soliton.RankFourPoint.balanced_elsewhere
#print axioms AncientKRF.Soliton.StrictShrinker.full_period
#print axioms AncientKRF.Soliton.RankFourPoint.period_of_balance
#print axioms AncientKRF.Soliton.CriticalPeriod.bound
#print axioms AncientKRF.Soliton.RankFourPoint.least_speed
#check AncientKRF.Soliton.RankFourPoint.period
#print axioms AncientKRF.Soliton.RankFourPoint.period
#print axioms AncientKRF.Soliton.RankFourPoint.separated_gaps
#print axioms AncientKRF.Soliton.StrictShrinker.balanced_six
#print axioms AncientKRF.Soliton.RankFourPoint.six_isolated
#check AncientKRF.Soliton.RankFourPoint.six_outside
#print axioms AncientKRF.Soliton.RankFourPoint.six_outside
#print axioms AncientKRF.Soliton.Newton.squareRest_root
#print axioms AncientKRF.Soliton.Newton.squareDD_deriv
#print axioms AncientKRF.Soliton.Newton.squareTest_sign
#print axioms AncientKRF.Soliton.Newton.squareTest_limit
#check AncientKRF.Soliton.FastSlice.truncated_six
#print axioms AncientKRF.Soliton.FastSlice.truncated_six
#print axioms AncientKRF.Soliton.square_peak
#print axioms AncientKRF.Soliton.square_obstruction
#check AncientKRF.Soliton.RankFourPoint.resonance_six
#print axioms AncientKRF.Soliton.RankFourPoint.resonance_six
#print axioms AncientKRF.Soliton.ReturnSign.joint_minimum
#print axioms AncientKRF.Soliton.StrictShrinker.return_descent
#check AncientKRF.Soliton.ReturnSign.speed_ceiling
#print axioms AncientKRF.Soliton.ReturnSign.speed_ceiling
#print axioms AncientKRF.Soliton.RankFourPoint.single_slow
#print axioms AncientKRF.Soliton.RankFourPoint.uniform_of_one
#check AncientKRF.Soliton.RankFourPoint.paired_ends
#print axioms AncientKRF.Soliton.RankFourPoint.paired_ends
#print axioms AncientKRF.Soliton.least_matching
#print axioms AncientKRF.Soliton.FastSlice.least_spectrum
#check AncientKRF.Soliton.FastSlice.least_sign
#print axioms AncientKRF.Soliton.FastSlice.least_sign
#print axioms AncientKRF.Soliton.RankFourPoint.common_slow
#print axioms AncientKRF.Soliton.RankFourPoint.ends_cancel
#print axioms AncientKRF.Soliton.RankFourPoint.no_single_six
#print axioms AncientKRF.Soliton.RankFourPoint.equal_six
#check AncientKRF.Soliton.RankFourPoint.middle_six
#print axioms AncientKRF.Soliton.RankFourPoint.middle_six
#check AncientKRF.Soliton.FastSlice.regular_levels_six
#print axioms AncientKRF.Soliton.FastSlice.regular_levels_six
#check AncientKRF.Soliton.FastSlice.center_sum
#print axioms AncientKRF.Soliton.FastSlice.center_sum
#print axioms AncientKRF.Soliton.FastSlice.center_selected
#check AncientKRF.Soliton.FastSlice.fourth_six
#print axioms AncientKRF.Soliton.FastSlice.fourth_six
#print axioms AncientKRF.Soliton.RankFourPoint.one_return
#print axioms AncientKRF.Soliton.ReturnSign.unique_minimum
#print axioms AncientKRF.Soliton.RankFourPoint.fast_min
#print axioms AncientKRF.Soliton.RankFourPoint.opposite_fast
#print axioms AncientKRF.Soliton.RankFourPoint.fast_unique
#check AncientKRF.Soliton.RankFourPoint.fast_pair
#print axioms AncientKRF.Soliton.RankFourPoint.fast_pair
#print axioms AncientKRF.Soliton.Newton.Paired.three_values
#print axioms AncientKRF.Soliton.Newton.ThreeValues.product
#print axioms AncientKRF.Soliton.StrictShrinker.triple
#print axioms AncientKRF.Soliton.Triple.count
#check AncientKRF.Soliton.Triple.product
#print axioms AncientKRF.Soliton.Triple.product
#check AncientKRF.Soliton.Triple.value
#print axioms AncientKRF.Soliton.Triple.value
#check AncientKRF.Soliton.RankFourPoint.end_triples
#print axioms AncientKRF.Soliton.RankFourPoint.end_triples
#print axioms AncientKRF.Soliton.RankFourPoint.six_ends
#print axioms AncientKRF.Soliton.SixEnds.period
#print axioms AncientKRF.Soliton.SixEnds.lower_extreme
#print axioms AncientKRF.Soliton.SixEnds.trade
#print axioms AncientKRF.Soliton.SixEnds.second_end
#print axioms AncientKRF.Soliton.SixEnds.core_square
#print axioms AncientKRF.Soliton.FastSlice.strict_correction
#check AncientKRF.Soliton.SixEnds.no_second
#print axioms AncientKRF.Soliton.SixEnds.no_second
#print axioms AncientKRF.Soliton.SixEnds.second_hit
#print axioms AncientKRF.Soliton.SixEnds.second_data
#check AncientKRF.Soliton.SixEnds.second_saddle
#print axioms AncientKRF.Soliton.SixEnds.second_saddle
#print axioms AncientKRF.Soliton.SecondSaddle.large_gap
#print axioms AncientKRF.Soliton.four_offsets
#print axioms AncientKRF.Soliton.SecondSaddle.cancellation
#check AncientKRF.Soliton.SecondSaddle.not_both
#print axioms AncientKRF.Soliton.SecondSaddle.not_both
#print axioms AncientKRF.Soliton.SecondSaddle.other
#print axioms AncientKRF.Soliton.small_contribution
#print axioms AncientKRF.Soliton.exact_contribution
#print axioms AncientKRF.Soliton.SixEnds.tail_sign
#print axioms AncientKRF.Soliton.SixEnds.tail_cap
#print axioms AncientKRF.Soliton.SecondSaddle.estimate
#check AncientKRF.Soliton.SecondSaddle.five
#print axioms AncientKRF.Soliton.SecondSaddle.five
#print axioms AncientKRF.Soliton.SecondSaddle.third
#print axioms AncientKRF.Soliton.ThirdSaddle.tail
#check AncientKRF.Soliton.SecondSaddle.complement
#print axioms AncientKRF.Soliton.SecondSaddle.complement
#print axioms AncientKRF.Soliton.SixEnds.impossible
#check AncientKRF.Soliton.RankFourPoint.not_six
#print axioms AncientKRF.Soliton.RankFourPoint.not_six
#print axioms AncientKRF.Soliton.FastSlice.nondegenerate_six
#check AncientKRF.Soliton.StrictShrinker.nondegenerate_six
#print axioms AncientKRF.Soliton.StrictShrinker.nondegenerate_six
#check AncientKRF.Soliton.StrictShrinker.isolated_six
#print axioms AncientKRF.Soliton.StrictShrinker.isolated_six
#check AncientKRF.Soliton.StrictShrinker.finite_six
#print axioms AncientKRF.Soliton.StrictShrinker.finite_six
#print axioms AncientKRF.Soliton.return_mono
#check AncientKRF.Soliton.StrictShrinker.nested_fixed
#print axioms AncientKRF.Soliton.StrictShrinker.nested_fixed
#print axioms AncientKRF.Soliton.StrictShrinker.return_inclusion
#print axioms AncientKRF.Soliton.StrictShrinker.single_return
#check AncientKRF.Soliton.FastSlice.two_returns
#print axioms AncientKRF.Soliton.FastSlice.two_returns
#print axioms AncientKRF.Soliton.FastSlice.two_period
#check AncientKRF.Soliton.SymmetricSaddle.period
#print axioms AncientKRF.Soliton.SymmetricSaddle.period
#print axioms AncientKRF.Soliton.SymmetricSaddle.same
#print axioms AncientKRF.Soliton.SymmetricSaddle.offset
#check AncientKRF.Soliton.FastSlice.saddle_cases
#print axioms AncientKRF.Soliton.FastSlice.saddle_cases
#print axioms AncientKRF.Soliton.DominantWeight.sign
#check AncientKRF.Soliton.DominantWeight.link
#print axioms AncientKRF.Soliton.DominantWeight.link
#check AncientKRF.Soliton.FastSlice.linear_six
#print axioms AncientKRF.Soliton.FastSlice.linear_six
#print axioms AncientKRF.Soliton.ReturnSign.agree
#print axioms AncientKRF.Soliton.SixAxis.interior
#check AncientKRF.Soliton.Newton.ThreeValues.match_three
#print axioms AncientKRF.Soliton.Newton.ThreeValues.match_three
#print axioms AncientKRF.Soliton.WeightDrop.two
#print axioms AncientKRF.Soliton.SixAxis.drop
#print axioms AncientKRF.Soliton.Triple.transport
#print axioms AncientKRF.Soliton.SixAxis.transport
#print axioms AncientKRF.Soliton.SixAxis.launch
#print axioms AncientKRF.Soliton.SixAxis.arrive
#print axioms AncientKRF.Soliton.SixAxis.width
#check AncientKRF.Soliton.SixAxis.large_launch
#print axioms AncientKRF.Soliton.SixAxis.large_launch
#check AncientKRF.Soliton.RepeatedEnds.fast
#print axioms AncientKRF.Soliton.RepeatedEnds.fast
#print axioms AncientKRF.Soliton.OneWay.unique
#print axioms AncientKRF.Soliton.OneWay.avoid
#print axioms AncientKRF.Soliton.SixAxis.one_way
#print axioms AncientKRF.Soliton.RepeatedEnds.saddle
#print axioms AncientKRF.Soliton.SixAxis.uncancelled
#check AncientKRF.Soliton.RepeatedEnds.unequal
#print axioms AncientKRF.Soliton.RepeatedEnds.unequal
#print axioms AncientKRF.Soliton.SixAxis.side
#print axioms AncientKRF.Soliton.SixAxis.backward
#print axioms AncientKRF.Soliton.SixAxis.forward
#check AncientKRF.Soliton.RepeatedEnds.distinguished
#print axioms AncientKRF.Soliton.RepeatedEnds.distinguished
#print axioms AncientKRF.Soliton.repeated_terms
#print axioms AncientKRF.Soliton.repeated_count
#check AncientKRF.Soliton.SixAxis.saddle_count
#print axioms AncientKRF.Soliton.SixAxis.saddle_count
#check AncientKRF.Soliton.RepeatedEnds.impossible
#print axioms AncientKRF.Soliton.RepeatedEnds.impossible
#print axioms AncientKRF.Soliton.SixSpectrum.reverse
#print axioms AncientKRF.Soliton.StrictShrinker.pair_triple
#check AncientKRF.Soliton.FastSlice.distinct_ends
#print axioms AncientKRF.Soliton.FastSlice.distinct_ends
#check AncientKRF.Soliton.FastSlice.spectrum_six
#print axioms AncientKRF.Soliton.FastSlice.spectrum_six
#print axioms AncientKRF.Soliton.SixSpectrum.large
#print axioms AncientKRF.Soliton.DirectedSaddle.nonreturn
#print axioms AncientKRF.Soliton.MiddleTriple.catch_small
#print axioms AncientKRF.Soliton.MiddleTriple.catch_large
#print axioms AncientKRF.Soliton.canonical_terms
#check AncientKRF.Soliton.SymmetricSaddle.linear
#print axioms AncientKRF.Soliton.SymmetricSaddle.linear
#print axioms AncientKRF.Soliton.MiddleTriple.others
#print axioms AncientKRF.Soliton.MiddleTriple.cancellation
#print axioms AncientKRF.Soliton.FastSlice.full_fourth
#check AncientKRF.Soliton.MiddleTriple.no_both
#print axioms AncientKRF.Soliton.MiddleTriple.no_both
#print axioms AncientKRF.Soliton.SixSpectrum.no_cross
#check AncientKRF.Soliton.SixSpectrum.one_small
#print axioms AncientKRF.Soliton.SixSpectrum.one_small
#print axioms AncientKRF.Soliton.SixSpectrum.pin
#print axioms AncientKRF.Soliton.MiddleTriple.residual
#check AncientKRF.Soliton.MiddleTriple.no_half
#print axioms AncientKRF.Soliton.MiddleTriple.no_half
#check AncientKRF.Soliton.FastSlice.upper_pair
#print axioms AncientKRF.Soliton.FastSlice.upper_pair
#print axioms AncientKRF.Soliton.UpperPair.force
#print axioms AncientKRF.Soliton.UpperPair.other
#check AncientKRF.Soliton.OtherTriple.deficit
#print axioms AncientKRF.Soliton.OtherTriple.deficit
#print axioms AncientKRF.Soliton.OtherTriple.positive_point
#check AncientKRF.Soliton.OtherTriple.period
#print axioms AncientKRF.Soliton.OtherTriple.period
#print axioms AncientKRF.Soliton.DirectedSaddle.oriented
#check AncientKRF.Soliton.DirectedSaddle.large_nonpos
#print axioms AncientKRF.Soliton.DirectedSaddle.large_nonpos
#check AncientKRF.Soliton.FastSlice.not_six
#print axioms AncientKRF.Soliton.FastSlice.not_six
#check AncientKRF.Soliton.StrictShrinker.constant_six
#print axioms AncientKRF.Soliton.StrictShrinker.constant_six
#check AncientKRF.CompactFailure.at_least_eight
#print axioms AncientKRF.CompactFailure.at_least_eight
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_compact_lt_eight
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_compact_lt_eight
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_compact_six
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_compact_six
#print axioms AncientKRF.Product.RicciFactor.symmetric_compact_lt_eight
#check AncientKRF.AncientFlow.KappaSolution.classification_iff_compact_model_lt_eight
#print axioms AncientKRF.AncientFlow.KappaSolution.classification_iff_compact_model_lt_eight
#check AncientKRF.TwoPlanes.pairRangeOver_compact
#print axioms AncientKRF.TwoPlanes.pairRangeOver_compact
#print axioms AncientKRF.TwoPlanes.pair_form_bound_over
#print axioms AncientKRF.TwoPlanes.observations_over
#print axioms AncientKRF.TwoPlanes.peak_outside
#check AncientKRF.TwoPlanes.null_horizontal_over
#print axioms AncientKRF.TwoPlanes.null_horizontal_over
#print axioms AncientKRF.TwoPlanes.compact_nullPairs_over
#check AncientKRF.TwoPlanes.local_nullPairs
#print axioms AncientKRF.TwoPlanes.local_nullPairs
#print axioms AncientKRF.TwoPlanes.LocalPairs.support_curve
#print axioms AncientKRF.TwoPlanes.LocalPairs.transport
#check AncientKRF.TwoPlanes.null_parallel_local
#print axioms AncientKRF.TwoPlanes.null_parallel_local
#print axioms AncientKRF.TwoPlanes.local_curve_with_velocity
#check AncientKRF.TwoPlanes.TransportedSlots.local_commutator
#print axioms AncientKRF.TwoPlanes.TransportedSlots.local_commutator
#print axioms AncientKRF.TwoPlanes.LocalPairs.isometry
#print axioms AncientKRF.TwoPlanes.LocalPairs.extend_annihilator
#print axioms AncientKRF.TwoPlanes.LocalPairs.commutator
#print axioms AncientKRF.TwoPlanes.LocalJet.parallel_at_of_algebra
#print axioms AncientKRF.TwoPlanes.curvature_member_local
#print axioms AncientKRF.TwoPlanes.derivative_member_local
#check AncientKRF.TwoPlanes.parallel_at_of_irreducible_local
#print axioms AncientKRF.TwoPlanes.parallel_at_of_irreducible_local
#print axioms AncientKRF.TwoPlanes.LocalPairs.block_field
#check AncientKRF.TwoPlanes.BlockField.local_projection_parallel
#print axioms AncientKRF.TwoPlanes.BlockField.local_projection_parallel
#print axioms AncientKRF.TwoPlanes.irreducible_of_no_split
#check AncientKRF.TwoPlanes.parallel_or_positive_of_no_split
#print axioms AncientKRF.TwoPlanes.parallel_or_positive_of_no_split
#check AncientKRF.Product.RicciFactor.split_or_positive
#print axioms AncientKRF.Product.RicciFactor.split_or_positive
#print axioms AncientKRF.Backward.SphereAt.not_strict
#check AncientKRF.Backward.Blowdown.rank_bounds_of_strict
#print axioms AncientKRF.Backward.Blowdown.rank_bounds_of_strict
#check AncientKRF.Product.RicciFactor.split_of_sphere
#print axioms AncientKRF.Product.RicciFactor.split_of_sphere
#print axioms AncientKRF.Radius.small_radius
#check AncientKRF.Radius.uniform_framed_balls
#print axioms AncientKRF.Radius.uniform_framed_balls
#print axioms AncientKRF.TwoPlanes.mix_of_framed
#print axioms AncientKRF.TwoPlanes.TangentReflection.global_of_mix
#print axioms AncientKRF.TwoPlanes.TangentReflection.complete_metric_product
#check AncientKRF.AncientFlow.KappaSolution.metric_product_of_parallel
#print axioms AncientKRF.AncientFlow.KappaSolution.metric_product_of_parallel
#print axioms AncientKRF.rm_doubled_bound
#check AncientKRF.AncientFlow.KappaSolution.double_isometry
#print axioms AncientKRF.AncientFlow.KappaSolution.double_isometry
#check AncientKRF.Rectangles.blocks_of_exchange
#print axioms AncientKRF.Rectangles.blocks_of_exchange
#print axioms AncientKRF.Rectangles.RectangleLaw.isometry
#check AncientKRF.Rectangles.RectangleLaw.later
#print axioms AncientKRF.Rectangles.RectangleLaw.later
#print axioms AncientKRF.Rectangles.coordEnd_apply
#check AncientKRF.TwoPlanes.NullBlock.repeat
#print axioms AncientKRF.TwoPlanes.NullBlock.repeat
#check AncientKRF.Rectangles.RectangleLaw.eq_of_coordEnd
#print axioms AncientKRF.Rectangles.RectangleLaw.eq_of_coordEnd
#print axioms AncientKRF.Rectangles.coordEnd_null
#print axioms AncientKRF.Rectangles.Realized.null
#check AncientKRF.AncientFlow.KappaSolution.fixed_exchange
#print axioms AncientKRF.AncientFlow.KappaSolution.fixed_exchange
#check AncientKRF.Product.RicciFactor.fixed_or_strict
#print axioms AncientKRF.Product.RicciFactor.fixed_or_strict
#check AncientKRF.Product.RicciFactor.fixed_of_sphere
#print axioms AncientKRF.Product.RicciFactor.fixed_of_sphere
#check AncientKRF.Harnack.Past.data
#print axioms AncientKRF.Harnack.Past.data
#print axioms AncientKRF.Harnack.Past.system_bounds
#print axioms AncientKRF.Harnack.Past.excludes
#print axioms AncientKRF.Harnack.Past.exhaustion
#print axioms AncientKRF.Harnack.Past.preservation
#print axioms AncientKRF.Harnack.Past.continuous_tests
#check AncientKRF.Harnack.Past.finite
#print axioms AncientKRF.Harnack.Past.finite
#print axioms AncientKRF.Harnack.Past.paired_nonneg
#check AncientKRF.Harnack.Past.equality
#print axioms AncientKRF.Harnack.Past.equality
#print axioms AncientKRF.Harnack.Past.scalar_mono
#check AncientKRF.AncientFlow.scalar_monotone_of_bounded
#print axioms AncientKRF.AncientFlow.scalar_monotone_of_bounded
#print axioms AncientKRF.Factor.earlier_balls
#print axioms AncientKRF.Factor.past_metric_comparison
#print axioms AncientKRF.Factor.past_ball_comparison
#print axioms AncientKRF.Factor.nc_of_earlier_balls
#check AncientKRF.Factor.kappa_of_product_nc
#print axioms AncientKRF.Factor.kappa_of_product_nc
#check AncientKRF.Factor.kappa_of_fixed_product
#print axioms AncientKRF.Factor.kappa_of_fixed_product
#print axioms AncientKRF.Factor.positive_of_product
#print axioms AncientKRF.Factor.product_topology
#check AncientKRF.Product.RicciFactor.decomposes_of_fixed
#print axioms AncientKRF.Product.RicciFactor.decomposes_of_fixed
#print axioms AncientKRF.Product.RicciFactor.smaller_noncompact
#print axioms AncientKRF.Product.RicciFactor.irreducible_noncompact
#check AncientKRF.Product.RicciFactor.strict_noncompact_six
#print axioms AncientKRF.Product.RicciFactor.strict_noncompact_six
#check AncientKRF.Backward.Blowdown.noncompact_six
#print axioms AncientKRF.Backward.Blowdown.noncompact_six
#check AncientKRF.AncientFlow.KappaSolution.strict_obstruction
#print axioms AncientKRF.AncientFlow.KappaSolution.strict_obstruction
#check AncientKRF.AncientFlow.KappaSolution.strict_obstruction_lt_eight
#print axioms AncientKRF.AncientFlow.KappaSolution.strict_obstruction_lt_eight
#print axioms AncientKRF.Sphere.Calculus.DiskCovered.contact
#check AncientKRF.Sphere.Ray.no_compact_disks
#print axioms AncientKRF.Sphere.Ray.no_compact_disks
#print axioms AncientKRF.Sphere.Dolbeault.disks_compact
#check AncientKRF.Sphere.Dolbeault.compact_image
#print axioms AncientKRF.Sphere.Dolbeault.compact_image
#print axioms AncientKRF.Sphere.Dolbeault.orthRight_unique
#print axioms AncientKRF.Sphere.Dolbeault.orthRight_change
#print axioms AncientKRF.Sphere.Dolbeault.orthRight_smooth
#print axioms AncientKRF.Sphere.Dolbeault.liftStructure_projects
#print axioms AncientKRF.Sphere.Dolbeault.liftStructure_square
#print axioms AncientKRF.Sphere.Dolbeault.lift_source_change
#print axioms AncientKRF.Sphere.Dolbeault.lift_target_change
#print axioms AncientKRF.Sphere.Dolbeault.Spray.limit
#print axioms AncientKRF.Sphere.Dolbeault.spray_overlap
#check AncientKRF.Sphere.Dolbeault.Spray.compact_image
#print axioms AncientKRF.Sphere.Dolbeault.Spray.compact_image
#print axioms AncientKRF.Sphere.Dolbeault.DominatingChart.uniform
#print axioms AncientKRF.Sphere.Dolbeault.DominatingChart.spray
#print axioms AncientKRF.Sphere.Dolbeault.DominatingChart.product
#print axioms AncientKRF.Backward.Blowdown.no_spray
#check AncientKRF.Backward.Blowdown.no_dominating
#print axioms AncientKRF.Backward.Blowdown.no_dominating
#check AncientKRF.Backward.Blowdown.no_dominated_factor
#print axioms AncientKRF.Backward.Blowdown.no_dominated_factor
#print axioms AncientKRF.Product.RicciFactor.compact_limit_obstruction
#check AncientKRF.AncientFlow.KappaSolution.compact_obstructions
#print axioms AncientKRF.AncientFlow.KappaSolution.compact_obstructions
#check AncientKRF.AncientFlow.KappaSolution.curve_obstruction_six
#print axioms AncientKRF.AncientFlow.KappaSolution.curve_obstruction_six
#print axioms AncientKRF.Sphere.Dolbeault.Motion.horizontal
#print axioms AncientKRF.Sphere.Dolbeault.Motion.move_derivative
#check AncientKRF.Sphere.Dolbeault.Motion.chart
#print axioms AncientKRF.Sphere.Dolbeault.Motion.chart
#print axioms AncientKRF.Sphere.Dolbeault.Motion.compose
#print axioms AncientKRF.Sphere.Dolbeault.Motion.compose_velocities
#print axioms AncientKRF.Sphere.Dolbeault.Motion.open_velocities
#print axioms AncientKRF.Sphere.Dolbeault.Attainable.finite
#print axioms AncientKRF.Sphere.Dolbeault.Attainable.fiber
#print axioms AncientKRF.Sphere.Dolbeault.Movable.global_span
#check AncientKRF.Sphere.Dolbeault.Movable.dominated
#print axioms AncientKRF.Sphere.Dolbeault.Movable.dominated
#print axioms AncientKRF.Sphere.Dolbeault.strain_bound
#print axioms AncientKRF.Sphere.Dolbeault.energy_zero
#print axioms AncientKRF.Sphere.Dolbeault.LinearVariation.rotate
#check AncientKRF.Sphere.Dolbeault.LinearVariation.unique
#print axioms AncientKRF.Sphere.Dolbeault.LinearVariation.unique
#print axioms AncientKRF.Sphere.Dolbeault.HolField.rotate
#check AncientKRF.Sphere.Dolbeault.HolField.preserves
#print axioms AncientKRF.Sphere.Dolbeault.HolField.preserves
#print axioms AncientKRF.Sphere.Dolbeault.HolField.rotate_generator
#print axioms AncientKRF.Sphere.Dolbeault.fieldFlow_joint
#print axioms AncientKRF.Sphere.Dolbeault.HolField.complex_derivative
#check AncientKRF.Sphere.Dolbeault.HolField.complex_linear
#print axioms AncientKRF.Sphere.Dolbeault.HolField.complex_linear
#print axioms AncientKRF.Sphere.Dolbeault.HolField.complex_generator
#check AncientKRF.Sphere.Dolbeault.SpanningFields.movable
#print axioms AncientKRF.Sphere.Dolbeault.SpanningFields.movable
#check AncientKRF.Sphere.Dolbeault.SpanningFields.dominated
#print axioms AncientKRF.Sphere.Dolbeault.SpanningFields.dominated
#print axioms AncientKRF.Sphere.Dolbeault.Reflections.reverse
#print axioms AncientKRF.Sphere.Dolbeault.Reflections.propagate_eq
#check AncientKRF.Sphere.Dolbeault.Reflections.joint
#print axioms AncientKRF.Sphere.Dolbeault.Reflections.joint
#check AncientKRF.Sphere.Dolbeault.reflection_family
#print axioms AncientKRF.Sphere.Dolbeault.reflection_family
#print axioms AncientKRF.Sphere.Dolbeault.reflection_center
#print axioms AncientKRF.Sphere.Dolbeault.reflection_path
#print axioms AncientKRF.Sphere.Dolbeault.IdentityPath.velocity_smooth
#print axioms AncientKRF.Sphere.Dolbeault.IdentityPath.mixed
#check AncientKRF.Sphere.Dolbeault.IdentityPath.holomorphic
#print axioms AncientKRF.Sphere.Dolbeault.IdentityPath.holomorphic
#check AncientKRF.Sphere.Dolbeault.symmetric_fields
#print axioms AncientKRF.Sphere.Dolbeault.symmetric_fields
#check AncientKRF.Sphere.Dolbeault.symmetric_dominated
#print axioms AncientKRF.Sphere.Dolbeault.symmetric_dominated
#check AncientKRF.AncientFlow.KappaSolution.immersion_obstruction
#print axioms AncientKRF.AncientFlow.KappaSolution.immersion_obstruction
#check AncientKRF.AncientFlow.KappaSolution.immersion_obstruction_six
#print axioms AncientKRF.AncientFlow.KappaSolution.immersion_obstruction_six
#print axioms AncientKRF.TwoPlanes.MaxLine.positive_ricci
#print axioms AncientKRF.TwoPlanes.MaxLine.turn
#print axioms AncientKRF.TwoPlanes.RoundMaximum.transport
#print axioms AncientKRF.TwoPlanes.MaxLine.radial
#print axioms AncientKRF.TwoPlanes.JacobiLine.unique
#print axioms AncientKRF.TwoPlanes.sineField_jacobi
#print axioms AncientKRF.TwoPlanes.GeodesicFan.jacobi
#print axioms AncientKRF.TwoPlanes.GeodesicFan.pole_derivative
#print axioms AncientKRF.TwoPlanes.RoundMaximum.angular
#print axioms AncientKRF.TwoPlanes.RoundMaximum.angular_cov
#print axioms AncientKRF.TwoPlanes.RoundFan.angular
#check AncientKRF.TwoPlanes.RoundFan.opposite
#print axioms AncientKRF.TwoPlanes.RoundFan.opposite
#print axioms AncientKRF.TwoPlanes.RoundFan.terminal
#print axioms AncientKRF.TwoPlanes.CompleteExp.reverse
#print axioms AncientKRF.TwoPlanes.RoundMaximum.fan
#print axioms AncientKRF.TwoPlanes.RoundFan.opposite_line
#check AncientKRF.TwoPlanes.RoundFan.returning
#print axioms AncientKRF.TwoPlanes.RoundFan.returning
#print axioms AncientKRF.TwoPlanes.radialAtan_smooth
#print axioms AncientKRF.TwoPlanes.sphereRadius_sine
#print axioms AncientKRF.TwoPlanes.sphereRadius_reciprocal
#print axioms AncientKRF.TwoPlanes.unitPhase_reciprocal
#print axioms AncientKRF.TwoPlanes.complex_direction
#print axioms AncientKRF.TwoPlanes.poleVector_derivative
#print axioms AncientKRF.TwoPlanes.stereo_ray_derivative
#print axioms AncientKRF.TwoPlanes.stereo_circle_derivative
#print axioms AncientKRF.TwoPlanes.MaxLine.at_origin
#print axioms AncientKRF.TwoPlanes.RoundFan.stereographic
#print axioms AncientKRF.TwoPlanes.RoundFan.transition
#print axioms AncientKRF.TwoPlanes.RoundMaximum.chart
#check AncientKRF.TwoPlanes.RoundMaximum.immersed
#print axioms AncientKRF.TwoPlanes.RoundMaximum.immersed
#print axioms AncientKRF.Sphere.Dolbeault.completeExp_compact
#print axioms AncientKRF.Product.RicciFactor.round_maximum
#check AncientKRF.Product.RicciFactor.immersed_sphere
#print axioms AncientKRF.Product.RicciFactor.immersed_sphere
#check AncientKRF.Product.RicciFactor.dominated_sphere
#print axioms AncientKRF.Product.RicciFactor.dominated_sphere
#check AncientKRF.Product.RicciFactor.smaller_compact_failure
#print axioms AncientKRF.Product.RicciFactor.smaller_compact_failure
#print axioms AncientKRF.Product.RicciFactor.compact_lt_ten
#check AncientKRF.AncientFlow.KappaSolution.compact_model_of_rank_lt_ten
#print axioms AncientKRF.AncientFlow.KappaSolution.compact_model_of_rank_lt_ten
#check AncientKRF.AncientFlow.KappaSolution.failure_to_compact
#print axioms AncientKRF.AncientFlow.KappaSolution.failure_to_compact
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_rank_lt_eight
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_of_rank_lt_eight
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_lt_eight
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_lt_eight
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_noncompact_lt_ten
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_noncompact_lt_ten
#check AncientKRF.AncientFlow.KappaSolution.shrinker_obstruction
#print axioms AncientKRF.AncientFlow.KappaSolution.shrinker_obstruction
#check AncientKRF.classification_through_iff_compact
#print axioms AncientKRF.classification_through_iff_compact
#check AncientKRF.classification_through_iff_soliton
#print axioms AncientKRF.classification_through_iff_soliton
#print axioms AncientKRF.Soliton.return_sum
#print axioms AncientKRF.Soliton.return_cancellation
#print axioms AncientKRF.Soliton.fill_intervals
#check AncientKRF.Soliton.sum_return_intervals
#print axioms AncientKRF.Soliton.sum_return_intervals
#check AncientKRF.Soliton.FastSlice.level_trace
#print axioms AncientKRF.Soliton.FastSlice.level_trace
#print axioms AncientKRF.Soliton.StrictShrinker.selection
#print axioms AncientKRF.Soliton.FastSlice.trace_negative
#print axioms AncientKRF.Soliton.FastSlice.interval_conflict
#check AncientKRF.Soliton.FastSlice.counts_fail
#print axioms AncientKRF.Soliton.FastSlice.counts_fail
#print axioms AncientKRF.Soliton.returning_card
#print axioms AncientKRF.Soliton.returning_split
#print axioms AncientKRF.Soliton.WeightEnumeration.dimension
#print axioms AncientKRF.Soliton.FastSlice.selection_size
#check AncientKRF.Soliton.FastSlice.index_or_deficit
#print axioms AncientKRF.Soliton.FastSlice.index_or_deficit
#print axioms AncientKRF.Soliton.WeightEnumeration.overlap
#print axioms AncientKRF.Soliton.WeightEnumeration.overlap_equal
#print axioms AncientKRF.Soliton.FastSlice.deficit
#check AncientKRF.Soliton.StrictShrinker.index_obstruction
#print axioms AncientKRF.Soliton.StrictShrinker.index_obstruction
#print axioms AncientKRF.Soliton.RadialChart.mfderiv_zero
#check AncientKRF.Soliton.RadialChart.inverse
#print axioms AncientKRF.Soliton.RadialChart.inverse
#print axioms AncientKRF.Soliton.fixed_leaf_chart
#print axioms AncientKRF.Rectangles.LeafChart.retract
#print axioms AncientKRF.Rectangles.LeafChart.injective
#print axioms AncientKRF.Soliton.fixed_full
#print axioms AncientKRF.Soliton.induced_fixed_metric
#print axioms AncientKRF.Soliton.Preserves.totally_geodesic
#check AncientKRF.Soliton.FixedInclusion.totally_geodesic
#print axioms AncientKRF.Soliton.FixedInclusion.totally_geodesic
#print axioms AncientKRF.Soliton.StrictShrinker.hol_field
#print axioms AncientKRF.Soliton.StrictShrinker.action_complex
#check AncientKRF.Soliton.StrictShrinker.fixed_manifold
#print axioms AncientKRF.Soliton.StrictShrinker.fixed_manifold
#print axioms AncientKRF.Soliton.FixedInclusion.tangent
#print axioms AncientKRF.Soliton.FixedInclusion.complex
#print axioms AncientKRF.Soliton.FixedInclusion.square
#print axioms AncientKRF.Soliton.FixedInclusion.orthogonal
#print axioms AncientKRF.Soliton.FixedInclusion.detect_smooth
#print axioms AncientKRF.Soliton.FixedInclusion.rotate
#print axioms AncientKRF.Soliton.FixedInclusion.smooth
#print axioms AncientKRF.Soliton.FixedInclusion.zero_defect
#print axioms AncientKRF.Soliton.cov_along_chart
#check AncientKRF.Soliton.FixedInclusion.along
#print axioms AncientKRF.Soliton.FixedInclusion.along
#check AncientKRF.Soliton.FixedInclusion.kahler
#print axioms AncientKRF.Soliton.FixedInclusion.kahler
#print axioms AncientKRF.Soliton.FixedInclusion.connection
#print axioms AncientKRF.Soliton.FixedInclusion.var_curvature
#print axioms AncientKRF.Soliton.surface_directions
#check AncientKRF.Soliton.FixedInclusion.curvature
#print axioms AncientKRF.Soliton.FixedInclusion.curvature
#print axioms AncientKRF.Soliton.FixedInclusion.rm
#check AncientKRF.Soliton.FixedInclusion.positive
#print axioms AncientKRF.Soliton.FixedInclusion.positive
#print axioms AncientKRF.Soliton.FixedInclusion.gradient
#print axioms AncientKRF.Soliton.FixedInclusion.hessian
#print axioms AncientKRF.Soliton.FixedInclusion.hol
#check AncientKRF.Soliton.StrictShrinker.fixed_hamiltonian
#print axioms AncientKRF.Soliton.StrictShrinker.fixed_hamiltonian
#print axioms AncientKRF.Soliton.Hamiltonian.hess
#print axioms AncientKRF.Soliton.Hamiltonian.inner_hess
#print axioms AncientKRF.Soliton.Hamiltonian.symmetric
#print axioms AncientKRF.Soliton.Hamiltonian.Eigen.rotate
#print axioms AncientKRF.Soliton.Hamiltonian.cov_hess_apply
#check AncientKRF.Soliton.Hamiltonian.hess_ricci_identity
#print axioms AncientKRF.Soliton.Hamiltonian.hess_ricci_identity
#print axioms AncientKRF.Soliton.Hamiltonian.cov_inner
#print axioms AncientKRF.Soliton.Hamiltonian.cov_hess_commute
#print axioms AncientKRF.Soliton.Hamiltonian.cov_move
#print axioms AncientKRF.Soliton.Hamiltonian.cov_diag
#check AncientKRF.Soliton.Hamiltonian.closed
#print axioms AncientKRF.Soliton.Hamiltonian.closed
#print axioms AncientKRF.Soliton.Hamiltonian.eigenbasis
#print axioms AncientKRF.Soliton.Hamiltonian.mem_space
#print axioms AncientKRF.Soliton.Hamiltonian.even_space
#print axioms AncientKRF.Soliton.Hamiltonian.eigen_count
#print axioms AncientKRF.Soliton.Hamiltonian.paired
#print axioms AncientKRF.Soliton.Hamiltonian.newton_succ
#print axioms AncientKRF.Soliton.Hamiltonian.newton_weight
#print axioms AncientKRF.Soliton.Hamiltonian.trace_formula
#print axioms AncientKRF.Soliton.Hamiltonian.newton_top
#print axioms AncientKRF.Soliton.Hamiltonian.hess_dual
#print axioms AncientKRF.Soliton.Hamiltonian.newton_dual
#print axioms AncientKRF.Soliton.Hamiltonian.cov_product
#print axioms AncientKRF.Soliton.Hamiltonian.newton_variation
#print axioms AncientKRF.Soliton.Hamiltonian.contract_succ
#check AncientKRF.Soliton.Hamiltonian.contract_zero
#print axioms AncientKRF.Soliton.Hamiltonian.contract_zero
#check AncientKRF.Soliton.Hamiltonian.div_current
#print axioms AncientKRF.Soliton.Hamiltonian.div_current
#print axioms AncientKRF.Soliton.Hamiltonian.current_deriv
#print axioms AncientKRF.Soliton.Hamiltonian.newton_comm
#print axioms AncientKRF.Soliton.Hamiltonian.gradSq_deriv
#print axioms AncientKRF.Soliton.Hamiltonian.square_current
#print axioms AncientKRF.Soliton.Hamiltonian.div_balance
#print axioms AncientKRF.Soliton.Hamiltonian.regularPart_integrable
#print axioms AncientKRF.Soliton.Hamiltonian.coef_cont
#print axioms AncientKRF.Soliton.Hamiltonian.errorPart_integrable
#print axioms AncientKRF.Soliton.Hamiltonian.error_pole_bound
#print axioms AncientKRF.Soliton.Hamiltonian.regular_bound
#print axioms AncientKRF.Soliton.Hamiltonian.balance_integral
#print axioms AncientKRF.Soliton.Hamiltonian.balance_limit
#print axioms AncientKRF.Soliton.Hamiltonian.moment_limit
#print axioms AncientKRF.Soliton.Hamiltonian.apply_critical
#print axioms AncientKRF.Soliton.Hamiltonian.pseudo_action
#print axioms AncientKRF.Soliton.Hamiltonian.pseudo_commute
#print axioms AncientKRF.Soliton.Hamiltonian.div_projected
#print axioms AncientKRF.Soliton.Hamiltonian.pseudo_bound
#print axioms AncientKRF.Soliton.Hamiltonian.projected_estimate
#print axioms AncientKRF.Soliton.Hamiltonian.projected_limit
#print axioms AncientKRF.Soliton.Hamiltonian.projected_mono
#print axioms AncientKRF.Soliton.Hamiltonian.projected_uniform
#print axioms AncientKRF.Soliton.Hamiltonian.level_estimate
#print axioms AncientKRF.Soliton.Hamiltonian.critical_bound
#check AncientKRF.Soliton.Hamiltonian.root_moment
#print axioms AncientKRF.Soliton.Hamiltonian.root_moment
#check AncientKRF.Soliton.Hamiltonian.count
#print axioms AncientKRF.Soliton.Hamiltonian.count
#print axioms AncientKRF.Soliton.FixedHamiltonian.critical
#print axioms AncientKRF.Soliton.FixedHamiltonian.square
#print axioms AncientKRF.Soliton.FixedHamiltonian.eigen
#print axioms AncientKRF.Soliton.FixedHamiltonian.nullity_le
#check AncientKRF.Soliton.FixedHamiltonian.controlled
#print axioms AncientKRF.Soliton.FixedHamiltonian.controlled
#check AncientKRF.Soliton.FastSlice.no_deficit
#print axioms AncientKRF.Soliton.FastSlice.no_deficit
#check AncientKRF.Soliton.StrictShrinker.must_overlap
#print axioms AncientKRF.Soliton.StrictShrinker.must_overlap
#print axioms AncientKRF.Soliton.FastSlice.of_turn
#check AncientKRF.Soliton.FastSlice.transport_weights
#print axioms AncientKRF.Soliton.FastSlice.transport_weights
#print axioms AncientKRF.Soliton.StrictShrinker.near_component
#print axioms AncientKRF.Soliton.StrictShrinker.near_value
#print axioms AncientKRF.Soliton.Hamiltonian.Eigen.signed_mul
#print axioms AncientKRF.Soliton.Hamiltonian.signed_critical
#print axioms AncientKRF.Soliton.signedCount_split
#print axioms AncientKRF.Soliton.WeightEnumeration.signed_count
#check AncientKRF.Soliton.FixedHamiltonian.nonpositive_frame
#print axioms AncientKRF.Soliton.FixedHamiltonian.nonpositive_frame
#check AncientKRF.Soliton.FixedHamiltonian.piece
#print axioms AncientKRF.Soliton.FixedHamiltonian.piece
#print axioms AncientKRF.Soliton.Hamiltonian.dim_nonempty
#print axioms AncientKRF.Soliton.Hamiltonian.Overlap.pos
#print axioms AncientKRF.Soliton.FixedHamiltonian.overlap
#check AncientKRF.Soliton.StrictShrinker.hamiltonian_obstruction
#print axioms AncientKRF.Soliton.StrictShrinker.hamiltonian_obstruction
#print axioms AncientKRF.Frankel.log_test
#print axioms AncientKRF.Frankel.Closest.first_energy
#check AncientKRF.Frankel.Closest.log_variation
#print axioms AncientKRF.Frankel.Closest.log_variation
#print axioms AncientKRF.Frankel.Closest.slanted
#print axioms AncientKRF.Frankel.quadratic_bound
#print axioms AncientKRF.Frankel.pair_density
#print axioms AncientKRF.Frankel.Closest.log_pair
#check AncientKRF.Frankel.Closest.levi_bound
#print axioms AncientKRF.Frankel.Closest.levi_bound
#print axioms AncientKRF.Frankel.Closest.sum_lt
#check AncientKRF.Frankel.sum_lt
#print axioms AncientKRF.Frankel.sum_lt
#print axioms AncientKRF.Frankel.compact_unitPairs
#print axioms AncientKRF.Frankel.continuous_rotation
#print axioms AncientKRF.Frankel.continuous_bisection
#check AncientKRF.Frankel.lower_bisection
#print axioms AncientKRF.Frankel.lower_bisection
#print axioms AncientKRF.Soliton.map_along
#print axioms AncientKRF.Soliton.map_defect_J
#check AncientKRF.Soliton.map_defect_pair
#print axioms AncientKRF.Soliton.map_defect_pair
#print axioms AncientKRF.Soliton.potential_second
#print axioms AncientKRF.Soliton.second_image
#print axioms AncientKRF.Frankel.integral_second
#print axioms AncientKRF.Frankel.levi_linear
#check AncientKRF.Soliton.Hamiltonian.levi_pull
#print axioms AncientKRF.Soliton.Hamiltonian.levi_pull
#print axioms AncientKRF.Soliton.Hamiltonian.rise_add
#print axioms AncientKRF.Soliton.Hamiltonian.rise_deriv
#print axioms AncientKRF.Soliton.Hamiltonian.expansion_deriv
#print axioms AncientKRF.Soliton.Hamiltonian.cost_cont
#print axioms AncientKRF.Soliton.Hamiltonian.cost_translate
#print axioms AncientKRF.Soliton.Hamiltonian.cost_bounds
#print axioms AncientKRF.Soliton.Hamiltonian.cost_regular
#check AncientKRF.Soliton.Hamiltonian.cost_levi
#print axioms AncientKRF.Soliton.Hamiltonian.cost_levi
#print axioms AncientKRF.Soliton.Hamiltonian.penalty_levi
#print axioms AncientKRF.Soliton.Hamiltonian.SlowSpace.levi_le
#print axioms AncientKRF.Soliton.Hamiltonian.hol_signed
#print axioms AncientKRF.Soliton.Hamiltonian.Controlled.sign
#check AncientKRF.Soliton.Hamiltonian.slow_sum_lt
#print axioms AncientKRF.Soliton.Hamiltonian.slow_sum_lt
#print axioms AncientKRF.Soliton.Band.Orbit.level_mono
#print axioms AncientKRF.Soliton.Band.Window.safe_closed
#print axioms AncientKRF.Soliton.Band.Window.floor
#print axioms AncientKRF.Soliton.Band.Window.propagate
#print axioms AncientKRF.Soliton.Band.Window.escape
#print axioms AncientKRF.Soliton.Band.uniform_escape
#check AncientKRF.Soliton.Band.free_minimum
#print axioms AncientKRF.Soliton.Band.free_minimum
#print axioms AncientKRF.Soliton.Band.Window.total_tail
#print axioms AncientKRF.Soliton.Band.Window.trapped_pair
#print axioms AncientKRF.Soliton.Band.Window.first_minimum
#check AncientKRF.Soliton.Band.Window.select
#print axioms AncientKRF.Soliton.Band.Window.select
#print axioms AncientKRF.Soliton.Band.gap_at_boundary
#print axioms AncientKRF.Soliton.Band.build
#print axioms AncientKRF.Soliton.Hamiltonian.sample_fixed
#print axioms AncientKRF.Soliton.Hamiltonian.sample_cost
#check AncientKRF.Soliton.Hamiltonian.select_cost
#print axioms AncientKRF.Soliton.Hamiltonian.select_cost
#print axioms AncientKRF.Soliton.Hamiltonian.rise_size
#print axioms AncientKRF.Soliton.Hamiltonian.rise_increment
#print axioms AncientKRF.Soliton.Hamiltonian.fixed_of_equal
#check AncientKRF.Soliton.Hamiltonian.CriticalSubset.window
#print axioms AncientKRF.Soliton.Hamiltonian.CriticalSubset.window
#print axioms AncientKRF.Soliton.Hamiltonian.expansion_add
#print axioms AncientKRF.Soliton.Hamiltonian.SlowSpace.before
#print axioms AncientKRF.Soliton.Hamiltonian.SlowSpace.after
#check AncientKRF.Soliton.Hamiltonian.SlowNear.window
#print axioms AncientKRF.Soliton.Hamiltonian.SlowNear.window
#check AncientKRF.Soliton.Hamiltonian.Overlap.slow_failure
#print axioms AncientKRF.Soliton.Hamiltonian.Overlap.slow_failure

#print AncientKRF.CompactHermitianSymmetric
#print AncientKRF.AncientFlow.KappaSolution
#print AncientKRF.SliceNoncollapsed
#print axioms AncientKRF.Soliton.Band.decay_rate
#print axioms AncientKRF.Soliton.Band.increment
#print axioms AncientKRF.Soliton.Band.Short.diameter
#print axioms AncientKRF.Soliton.Band.projected_distance
#print axioms AncientKRF.Soliton.Band.scalar_growth
#print axioms AncientKRF.Soliton.Band.derivative_control
#print axioms AncientKRF.Soliton.Band.terminal_space
#check AncientKRF.Soliton.Band.local_derivative
#print axioms AncientKRF.Soliton.Band.local_derivative
#print axioms AncientKRF.Soliton.Hamiltonian.kernel_critical
#print axioms AncientKRF.Soliton.Hamiltonian.Eigen.multiplier
#print axioms AncientKRF.Soliton.Hamiltonian.ham_square_hess
#print axioms AncientKRF.Soliton.Hamiltonian.kernel_projection
#print axioms AncientKRF.Soliton.Hamiltonian.transverse_distance
#check AncientKRF.Soliton.Hamiltonian.distance_critical
#print axioms AncientKRF.Soliton.Hamiltonian.distance_critical
#print axioms AncientKRF.Soliton.Hamiltonian.NonpositiveFrame.final_space
#print axioms AncientKRF.Soliton.Hamiltonian.mode_eq
#print axioms AncientKRF.Soliton.Hamiltonian.Comparable.component
#print axioms AncientKRF.Soliton.Hamiltonian.Comparable.tests
#print axioms AncientKRF.Soliton.Hamiltonian.chart_comparison
#print axioms AncientKRF.Soliton.Hamiltonian.RiseChart.semiconjugacy
#print axioms AncientKRF.Soliton.Hamiltonian.RiseChart.differential
#print axioms AncientKRF.Soliton.Hamiltonian.RiseChart.tests
#print axioms AncientKRF.Soliton.Hamiltonian.CriticalSubset.decay
#print axioms AncientKRF.Soliton.Hamiltonian.transfer_terminal
#print axioms AncientKRF.Soliton.Hamiltonian.uniform_local
#print axioms AncientKRF.Soliton.Hamiltonian.rise_energy
#print axioms AncientKRF.Soliton.Hamiltonian.rise_distance
#check AncientKRF.Soliton.Hamiltonian.RiseChart.locally_slow
#print axioms AncientKRF.Soliton.Hamiltonian.RiseChart.locally_slow
#print axioms AncientKRF.Soliton.Hamiltonian.CriticalSubset.slow_global
#check AncientKRF.Soliton.Hamiltonian.CriticalSubset.slow_near
#print axioms AncientKRF.Soliton.Hamiltonian.CriticalSubset.slow_near
#print axioms AncientKRF.Soliton.Hamiltonian.Overlap.contradiction
#check AncientKRF.Soliton.Hamiltonian.no_overlap
#print axioms AncientKRF.Soliton.Hamiltonian.no_overlap
#check AncientKRF.Soliton.StrictShrinker.constant
#print axioms AncientKRF.Soliton.StrictShrinker.constant
#check AncientKRF.lemma_3_2
#print axioms AncientKRF.lemma_3_2
#check AncientKRF.AncientFlow.KappaSolution.flat_model
#print axioms AncientKRF.AncientFlow.KappaSolution.flat_model
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_compact
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_compact
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_product
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_product
#check AncientKRF.theorem_3_3
#print axioms AncientKRF.theorem_3_3



