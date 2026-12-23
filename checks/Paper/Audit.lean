import FullKRF.LowCorollaries
import FullKRF.RealConnected
import FullKRF.ModelDimension
import FullKRF.ScalarDrop
import FullKRF.AlignedPair
import FullKRF.RealMatching
import FullKRF.KahlerCartan
import FullKRF.RigidPair
import FullKRF.FactorProjection
import FullKRF.AssignedScale
import FullKRF.FrameLifts
import FullKRF.ChartTangent
import FullKRF.JetRiemann
import FullKRF.ComplexWeight
import FullKRF.ChartAssignment
import FullKRF.InteriorExtraction
import FullKRF.Paper313
import FullKRF.InteriorBound
import FullKRF.WindowModel
import FullKRF.PeakControl
import FullKRF.Paper315
import FullKRF.Paper29
import FullKRF.FiberIntrinsic
import FullKRF.UniformAtlas
import FullKRF.SharedOrder
import FullKRF.JointMatching
import FullKRF.MarkedEstimates
import FullKRF.ComponentDecay
import FullKRF.SmoothModels
import FullKRF.Paper314
import FullKRF.ObcReaction
import FullKRF.Paper317
import FullKRF.MotionExpansion
import FullKRF.BoundedActions
import FullKRF.OrthogonalGroup
import FullKRF.Paper26
import FullKRF.Paper211
import FullKRF.ParallelCover
import FullKRF.ParallelShrink
import FullKRF.PicGeometry
import FullKRF.PicClassification
import FullKRF.ShrinkStrict
import FullKRF.ShrinkAlternative
import FullKRF.RoundAlternative
import FullKRF.PicRestricted
import FullKRF.PicNullEverywhere
import FullKRF.RoundHolonomy
import FullKRF.RealIrreducible
import FullKRF.RealDecomposition
import FullKRF.ScaleUpgrade
import FullKRF.RealSplitParallel
import FullKRF.RealFourFlow
import FullKRF.RealFlowPositive
import FullKRF.ScaleEquation
import FullKRF.RealLimitReduction
import FullKRF.ShrinkFour
import FullKRF.RealEarlyFive
import FullKRF.SimonsRicciAlternative
import FullKRF.ShrinkObstructionRicci
import FullKRF.RealEarlyAlternative
import FullKRF.SimonsQContact
import FullKRF.SimonsMetricDominates
import FullKRF.DualDistance
import FullKRF.SimonsQRigid
import FullKRF.PicComparisonOrthonormal
import FullKRF.PicComparisonSupport
import FullKRF.Paper23
import FullKRF.RealBoundaryReduction
import FullKRF.RealAsymptotic
import FullKRF.ForwardBlowup
import FullKRF.RealSphereReduction
import FullKRF.SphereFocus
import FullKRF.Paper12
import FullKRF.SolitonProduct
import FullKRF.SolitonDescent
import KRFPast.EveryDimension
import KRFRank.Paper33
import FullKRF.SolitonQuotient
import FullKRF.RealDirections
import FullKRF.RealCenteredChart
import FullKRF.ShrinkBounded
import FullKRF.ModelTerminalRate
import FullKRF.RevisedCover
import Lean.Util.CollectAxioms

/-! # Audit every declaration in every imported full-paper module -/

open Lean
set_option maxHeartbeats 5000000 in
run_cmd do
  let h := (← getEnv).header
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut mods : Nat := 0
  for mod in h.moduleNames, data in h.moduleData do
    unless (`FullKRF).isPrefixOf mod do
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

#check AncientKRF.Paper.KahlerData.scalar_equal_before
#print axioms AncientKRF.Paper.KahlerData.scalar_equal_before
#check AncientKRF.Paper.KahlerData.uniform_of_past
#print axioms AncientKRF.Paper.KahlerData.uniform_of_past
#check AncientKRF.Paper.select_ball
#print axioms AncientKRF.Paper.select_ball
#check AncientKRF.Paper.select_time
#print axioms AncientKRF.Paper.select_time
#check AncientKRF.Paper.KahlerData.pick
#print axioms AncientKRF.Paper.KahlerData.pick
#check AncientKRF.Paper.KahlerData.blowups
#print axioms AncientKRF.Paper.KahlerData.blowups
#check AncientKRF.Paper.Blowups.estimate
#print axioms AncientKRF.Paper.Blowups.estimate
#check AncientKRF.Paper.Blowups.volume
#print axioms AncientKRF.Paper.Blowups.volume
#check AncientKRF.Paper.Blowups.derivatives
#print axioms AncientKRF.Paper.Blowups.derivatives
#check AncientKRF.Paper.Blowups.extract
#print axioms AncientKRF.Paper.Blowups.extract
#check AncientKRF.Paper.Extract.smooth_slice
#print axioms AncientKRF.Paper.Extract.smooth_slice
#check AncientKRF.Paper.no_deep_unit
#print axioms AncientKRF.Paper.no_deep_unit
#check AncientKRF.Paper.Extract.normalized
#print axioms AncientKRF.Paper.Extract.normalized
#check AncientKRF.Paper.Extract.upper
#print axioms AncientKRF.Paper.Extract.upper
#check AncientKRF.Paper.Extract.kahler
#print axioms AncientKRF.Paper.Extract.kahler
#check AncientKRF.Paper.Extract.bk
#print axioms AncientKRF.Paper.Extract.bk
#check AncientKRF.Paper.Extract.complete_slice
#print axioms AncientKRF.Paper.Extract.complete_slice
#check AncientKRF.Paper.Extract.noncollapse_of_complete
#print axioms AncientKRF.Paper.Extract.noncollapse_of_complete
#check AncientKRF.Paper.Extract.kappa
#print axioms AncientKRF.Paper.Extract.kappa
#check AncientKRF.Paper.Extract.impossible
#print axioms AncientKRF.Paper.Extract.impossible
#check AncientKRF.Paper.KahlerData.past_bounds
#print axioms AncientKRF.Paper.KahlerData.past_bounds
#check AncientKRF.Paper.KahlerData.uniform
#print axioms AncientKRF.Paper.KahlerData.uniform
#check AncientKRF.Paper.KahlerData.solution
#print axioms AncientKRF.Paper.KahlerData.solution
#check AncientKRF.proposition_3_16
#print axioms AncientKRF.proposition_3_16
#check AncientKRF.theorem_1_1_compact
#print axioms AncientKRF.theorem_1_1_compact
#check AncientKRF.theorem_1_1
#print axioms AncientKRF.theorem_1_1
#check AncientKRF.Paper.PIC2.bisectional
#print axioms AncientKRF.Paper.PIC2.bisectional
#check AncientKRF.Paper.WeakPIC2.sectional
#print axioms AncientKRF.Paper.WeakPIC2.sectional
#check AncientKRF.Paper.PIC2.ricci
#print axioms AncientKRF.Paper.PIC2.ricci
#check AncientKRF.Paper.realKappa_of_typeI
#print axioms AncientKRF.Paper.realKappa_of_typeI
#check AncientKRF.Paper.lemma_2_9_i
#print axioms AncientKRF.Paper.lemma_2_9_i
#check AncientKRF.Paper.PIC2.pull
#print axioms AncientKRF.Paper.PIC2.pull
#check AncientKRF.Paper.PIC2.closed
#print axioms AncientKRF.Paper.PIC2.closed
#check AncientKRF.Paper.PIC2.scale
#print axioms AncientKRF.Paper.PIC2.scale
#check AncientKRF.RealBackward.pic
#print axioms AncientKRF.RealBackward.pic
#check AncientKRF.RealBackward.full
#print axioms AncientKRF.RealBackward.full
#check AncientKRF.RealBackward.blowdown
#print axioms AncientKRF.RealBackward.blowdown
#check AncientKRF.RealPropagation.RicNonneg.diag
#print axioms AncientKRF.RealPropagation.RicNonneg.diag
#check AncientKRF.RealPropagation.detect_real
#print axioms AncientKRF.RealPropagation.detect_real
#check AncientKRF.Paper.PIC2.scalar_positive
#print axioms AncientKRF.Paper.PIC2.scalar_positive
#check AncientKRF.RealBackward.fixed_blowdown
#print axioms AncientKRF.RealBackward.fixed_blowdown
#check AncientKRF.RealBackward.all_times
#print axioms AncientKRF.RealBackward.all_times
#check AncientKRF.RealReduced.distance_lower
#print axioms AncientKRF.RealReduced.distance_lower
#check AncientKRF.RealReduced.volume_limit
#print axioms AncientKRF.RealReduced.volume_limit
#check AncientKRF.RealReduced.tight
#print axioms AncientKRF.RealReduced.tight
#check AncientKRF.RealReduced.joint_modulus
#print axioms AncientKRF.RealReduced.joint_modulus
#check AncientKRF.RealReduced.terminal_minimizer
#print axioms AncientKRF.RealReduced.terminal_minimizer
#check AncientKRF.RealBackward.extract_window
#print axioms AncientKRF.RealBackward.extract_window
#check AncientKRF.RealBackward.mass_on_window
#print axioms AncientKRF.RealBackward.mass_on_window
#check AncientKRF.RealBackward.heat_extension
#print axioms AncientKRF.RealBackward.heat_extension
#check AncientKRF.RealBackward.shrinker_on_window
#print axioms AncientKRF.RealBackward.shrinker_on_window
#check AncientKRF.RealBackward.anchor_shrinker
#print axioms AncientKRF.RealBackward.anchor_shrinker
#check AncientKRF.RealBackward.fixed_shrinker
#print axioms AncientKRF.RealBackward.fixed_shrinker
#check AncientKRF.RealBackward.ratio_charts
#print axioms AncientKRF.RealBackward.ratio_charts
#check AncientKRF.RealBackward.ratio_shrinker
#print axioms AncientKRF.RealBackward.ratio_shrinker
#check AncientKRF.Paper.normalized_slices
#print axioms AncientKRF.Paper.normalized_slices
#check AncientKRF.Paper.lemma_2_9_ii_slices
#print axioms AncientKRF.Paper.lemma_2_9_ii_slices
#check AncientKRF.Paper.RicciShrinker.minima_close
#print axioms AncientKRF.Paper.RicciShrinker.minima_close
#check AncientKRF.Paper.RicciShrinker.packing_at_min
#print axioms AncientKRF.Paper.RicciShrinker.packing_at_min
#check AncientKRF.Paper.RicciShrinker.finite_pi_one
#print axioms AncientKRF.Paper.RicciShrinker.finite_pi_one
#check AncientKRF.Paper.RicciShrinker.order_of_volume
#print axioms AncientKRF.Paper.RicciShrinker.order_of_volume
#check AncientKRF.Paper.mean_from_slope
#print axioms AncientKRF.Paper.mean_from_slope
#check AncientKRF.Paper.ratio_bound
#print axioms AncientKRF.Paper.ratio_bound
#check AncientKRF.Paper.radial_density
#print axioms AncientKRF.Paper.radial_density
#check AncientKRF.Paper.jacobian_bound
#print axioms AncientKRF.Paper.jacobian_bound
#check AncientKRF.Paper.volume_le_of_potential
#print axioms AncientKRF.Paper.volume_le_of_potential
#check AncientKRF.Paper.potential_on_geodesic
#print axioms AncientKRF.Paper.potential_on_geodesic
#check AncientKRF.Paper.volume_at_min
#print axioms AncientKRF.Paper.volume_at_min
#check AncientKRF.Paper.uniform_shrinker_volume
#print axioms AncientKRF.Paper.uniform_shrinker_volume
#check AncientKRF.Paper.lemma_2_4
#print axioms AncientKRF.Paper.lemma_2_4
#check AncientKRF.Paper.RicciShrinker.finite_fundamentalGroup
#print axioms AncientKRF.Paper.RicciShrinker.finite_fundamentalGroup
#check AncientKRF.Paper.RealPresentation.quotient_map
#print axioms AncientKRF.Paper.RealPresentation.quotient_map
#check AncientKRF.Paper.RealPresentation.free
#print axioms AncientKRF.Paper.RealPresentation.free
#check AncientKRF.Paper.RealPresentation.isometry
#print axioms AncientKRF.Paper.RealPresentation.isometry
#check AncientKRF.Paper.RealPresentation.deckEquiv
#print axioms AncientKRF.Paper.RealPresentation.deckEquiv
#check AncientKRF.Paper.InRealModuli
#print axioms AncientKRF.Paper.InRealModuli
#check AncientKRF.Paper.eq_2_2
#print axioms AncientKRF.Paper.eq_2_2
#check AncientKRF.RealDeck.card_bound
#print axioms AncientKRF.RealDeck.card_bound
#check AncientKRF.Paper.RealKappa.finite_pi_one
#print axioms AncientKRF.Paper.RealKappa.finite_pi_one
#check AncientKRF.Paper.RealKappa.compact_cover
#print axioms AncientKRF.Paper.RealKappa.compact_cover
#check AncientKRF.Exhaustion.lift_compact
#print axioms AncientKRF.Exhaustion.lift_compact
#check AncientKRF.Exhaustion.onto_fiber
#print axioms AncientKRF.Exhaustion.onto_fiber
#check AncientKRF.Exhaustion.card_limit
#print axioms AncientKRF.Exhaustion.card_limit
#check AncientKRF.RealDeck.joined_fiber
#print axioms AncientKRF.RealDeck.joined_fiber
#check AncientKRF.RealBackward.order_mono
#print axioms AncientKRF.RealBackward.order_mono
#check AncientKRF.Paper.RealKappa.order_le_of_nonflat
#print axioms AncientKRF.Paper.RealKappa.order_le_of_nonflat
#check AncientKRF.Paper.commonBound_pos
#print axioms AncientKRF.Paper.commonBound_pos
#check AncientKRF.Paper.RicciShrinker.common_bound
#print axioms AncientKRF.Paper.RicciShrinker.common_bound
#check AncientKRF.Paper.RealKappa.typeI_order
#print axioms AncientKRF.Paper.RealKappa.typeI_order
#check AncientKRF.Paper.PIC2.norm_le
#print axioms AncientKRF.Paper.PIC2.norm_le
#check AncientKRF.Paper.minimum_scalar_bound
#print axioms AncientKRF.Paper.minimum_scalar_bound
#check AncientKRF.Paper.RealKappa.typeI_of_scalar_constant
#print axioms AncientKRF.Paper.RealKappa.typeI_of_scalar_constant
#check AncientKRF.Paper.SymmetricCover.scalar
#print axioms AncientKRF.Paper.SymmetricCover.scalar
#check AncientKRF.Paper.lemma_2_11_all_slices
#print axioms AncientKRF.Paper.lemma_2_11_all_slices
#check AncientKRF.Paper.SymmetricCover.deck_order
#print axioms AncientKRF.Paper.SymmetricCover.deck_order
#check AncientKRF.Paper.RicciShrinker.gaussian
#print axioms AncientKRF.Paper.RicciShrinker.gaussian
#check AncientKRF.Paper.presentation_of_isometry
#print axioms AncientKRF.Paper.presentation_of_isometry
#check AncientKRF.Paper.lemma_2_3_gaussian
#print axioms AncientKRF.Paper.lemma_2_3_gaussian
#check AncientKRF.Paper.presentation_of_compact_cover
#print axioms AncientKRF.Paper.presentation_of_compact_cover
#check AncientKRF.Paper.symmetry_of_radial
#print axioms AncientKRF.Paper.symmetry_of_radial
#check AncientKRF.Paper.lemma_2_3_surface
#print axioms AncientKRF.Paper.lemma_2_3_surface
#check AncientKRF.Paper.lemma_2_3_low
#print axioms AncientKRF.Paper.lemma_2_3_low
#check AncientKRF.Paper.RicciShrinker.compact_of_pos
#print axioms AncientKRF.Paper.RicciShrinker.compact_of_pos
#check AncientKRF.Paper.RicciShrinker.null_direction
#print axioms AncientKRF.Paper.RicciShrinker.null_direction
#check AncientKRF.Paper.round_factor
#print axioms AncientKRF.Paper.round_factor
#check AncientKRF.Paper.lemma_2_3_three
#print axioms AncientKRF.Paper.lemma_2_3_three
#check AncientKRF.Paper.lemma_2_3_le_three
#print axioms AncientKRF.Paper.lemma_2_3_le_three
#check AncientKRF.Paper.lemma_2_9_ii_moduli_low
#print axioms AncientKRF.Paper.lemma_2_9_ii_moduli_low
#check AncientKRF.Paper.ricci_drift
#print axioms AncientKRF.Paper.ricci_drift
#check AncientKRF.Paper.invariant_real_kernel
#print axioms AncientKRF.Paper.invariant_real_kernel
#check AncientKRF.Paper.PIC2.rm_zero_of_ricci_zero
#print axioms AncientKRF.Paper.PIC2.rm_zero_of_ricci_zero
#check AncientKRF.Paper.extends_real_null
#print axioms AncientKRF.Paper.extends_real_null
#check AncientKRF.Paper.RicciShrinker.parallel_direction
#print axioms AncientKRF.Paper.RicciShrinker.parallel_direction
#check AncientKRF.Paper.RicciShrinker.pos_of_compact
#print axioms AncientKRF.Paper.RicciShrinker.pos_of_compact
#check AncientKRF.Paper.RicciShrinker.split
#print axioms AncientKRF.Paper.RicciShrinker.split
#check AncientKRF.Paper.RicciShrinker.splitting
#print axioms AncientKRF.Paper.RicciShrinker.splitting
#check AncientKRF.Paper.CompactShrink.positive
#print axioms AncientKRF.Paper.CompactShrink.positive
#check AncientKRF.Paper.RicciShrinker.cover_splitting
#print axioms AncientKRF.Paper.RicciShrinker.cover_splitting
#check AncientKRF.Paper.ShrinkCover.quotient_map
#print axioms AncientKRF.Paper.ShrinkCover.quotient_map
#check AncientKRF.Paper.ShrinkCover.isometry
#print axioms AncientKRF.Paper.ShrinkCover.isometry
#check AncientKRF.Paper.ShrinkCover.free
#print axioms AncientKRF.Paper.ShrinkCover.free
#check AncientKRF.Paper.CompactShrink.potential_of_einstein
#print axioms AncientKRF.Paper.CompactShrink.potential_of_einstein
#check AncientKRF.Paper.lemma_2_3_centered_low
#print axioms AncientKRF.Paper.lemma_2_3_centered_low
#check AncientKRF.Paper.lemma_2_3_noncompact_le_four
#print axioms AncientKRF.Paper.lemma_2_3_noncompact_le_four
#check AncientKRF.Paper.CanonicalShrinking
#print axioms AncientKRF.Paper.CanonicalShrinking
#check AncientKRF.Paper.canonical_shrinking
#print axioms AncientKRF.Paper.canonical_shrinking
#check AncientKRF.Paper.CanonicalShrinking.at_one
#print axioms AncientKRF.Paper.CanonicalShrinking.at_one
#check AncientKRF.RealBackward.diffeo_of_compact_limit
#print axioms AncientKRF.RealBackward.diffeo_of_compact_limit
#check AncientKRF.RealBackward.compact_limit_iff
#print axioms AncientKRF.RealBackward.compact_limit_iff
#check AncientKRF.Paper.SelfSimilarLimit
#print axioms AncientKRF.Paper.SelfSimilarLimit
#check AncientKRF.Paper.lemma_2_9_ii_self_similar
#print axioms AncientKRF.Paper.lemma_2_9_ii_self_similar
#check AncientKRF.Paper.ModuliLimit
#print axioms AncientKRF.Paper.ModuliLimit
#check AncientKRF.Paper.lemma_2_9_ii_low
#print axioms AncientKRF.Paper.lemma_2_9_ii_low
#check AncientKRF.Paper.FlatModel.global
#print axioms AncientKRF.Paper.FlatModel.global
#check AncientKRF.Paper.FlatModel.compact_dim
#print axioms AncientKRF.Paper.FlatModel.compact_dim
#check AncientKRF.Paper.theorem_1_2_flat
#print axioms AncientKRF.Paper.theorem_1_2_flat
#check AncientKRF.Paper.RealSurface.round
#print axioms AncientKRF.Paper.RealSurface.round
#check AncientKRF.Paper.RealFlowCover.isometry
#print axioms AncientKRF.Paper.RealFlowCover.isometry
#check AncientKRF.Paper.RealFlowCover.free
#print axioms AncientKRF.Paper.RealFlowCover.free
#check AncientKRF.Paper.RealFlowCover.quotient_map
#print axioms AncientKRF.Paper.RealFlowCover.quotient_map
#check AncientKRF.Paper.RealFlowCover.of_compact_model
#print axioms AncientKRF.Paper.RealFlowCover.of_compact_model
#check AncientKRF.Paper.RealSurface.classification
#print axioms AncientKRF.Paper.RealSurface.classification
#check AncientKRF.Paper.RealKappa.classify_le_two
#print axioms AncientKRF.Paper.RealKappa.classify_le_two
#check AncientKRF.Paper.theorem_1_2_le_two
#print axioms AncientKRF.Paper.theorem_1_2_le_two
#check AncientKRF.Paper.theorem_2_10_le_two
#print axioms AncientKRF.Paper.theorem_2_10_le_two
#check AncientKRF.Paper.theorem_2_15_le_two
#print axioms AncientKRF.Paper.theorem_2_15_le_two
#check AncientKRF.Paper.theorem_1_2_kahler
#print axioms AncientKRF.Paper.theorem_1_2_kahler
#check AncientKRF.Paper.RealFlowCover.compact_iff
#print axioms AncientKRF.Paper.RealFlowCover.compact_iff
#check AncientKRF.Paper.RealFlowCover.trivial_cover
#print axioms AncientKRF.Paper.RealFlowCover.trivial_cover
#check AncientKRF.Paper.RealKappa.lifted
#print axioms AncientKRF.Paper.RealKappa.lifted
#check AncientKRF.Paper.typeI_iff_lift
#print axioms AncientKRF.Paper.typeI_iff_lift
#check AncientKRF.Paper.RealKappa.typeI_of_kahler_lift
#print axioms AncientKRF.Paper.RealKappa.typeI_of_kahler_lift
#check AncientKRF.Paper.RealFlowCover.descend
#print axioms AncientKRF.Paper.RealFlowCover.descend
#check AncientKRF.Paper.theorem_1_2_kahler_lift
#print axioms AncientKRF.Paper.theorem_1_2_kahler_lift
#check AncientKRF.Paper.theorem_2_10_kahler_lift
#print axioms AncientKRF.Paper.theorem_2_10_kahler_lift
#check AncientKRF.Paper.RealPresentation.split_deck
#print axioms AncientKRF.Paper.RealPresentation.split_deck
#check AncientKRF.Paper.RealPresentation.baseAction
#print axioms AncientKRF.Paper.RealPresentation.baseAction
#check AncientKRF.Paper.Atlas.orthogonal
#print axioms AncientKRF.Paper.Atlas.orthogonal
#check AncientKRF.Paper.Atlas.countable_cover
#print axioms AncientKRF.Paper.Atlas.countable_cover
#check AncientKRF.Paper.Atlas.baseMetric
#print axioms AncientKRF.Paper.Atlas.baseMetric
#check AncientKRF.Paper.Atlas.connected_open
#print axioms AncientKRF.Paper.Atlas.connected_open
#check AncientKRF.Paper.RealPresentation.commutes
#print axioms AncientKRF.Paper.RealPresentation.commutes
#check AncientKRF.Paper.RealPresentation.connected_chart
#print axioms AncientKRF.Paper.RealPresentation.connected_chart
#check AncientKRF.Paper.RealPresentation.singular_fiber
#print axioms AncientKRF.Paper.RealPresentation.singular_fiber
#check AncientKRF.Paper.RealPresentation.fiber_quotient
#print axioms AncientKRF.Paper.RealPresentation.fiber_quotient
#check AncientKRF.Paper.RealPresentation.FundamentalChart.quotient_cover
#print axioms AncientKRF.Paper.RealPresentation.FundamentalChart.quotient_cover
#check AncientKRF.Paper.chartScale_bounds
#print axioms AncientKRF.Paper.chartScale_bounds
#check AncientKRF.Paper.lemma_2_7
#print axioms AncientKRF.Paper.lemma_2_7
#check AncientKRF.Paper.RealPresentation.submetry
#print axioms AncientKRF.Paper.RealPresentation.submetry
#check AncientKRF.Paper.remark_2_8
#print axioms AncientKRF.Paper.remark_2_8
#check AncientKRF.Paper.remark_2_8_scale
#print axioms AncientKRF.Paper.remark_2_8_scale
#check AncientKRF.Paper.RealPresentation.chart_small
#print axioms AncientKRF.Paper.RealPresentation.chart_small
#check AncientKRF.Paper.RealPresentation.chart_large
#print axioms AncientKRF.Paper.RealPresentation.chart_large
#check AncientKRF.Paper.PointedComparison
#print axioms AncientKRF.Paper.PointedComparison
#check AncientKRF.Paper.RealClose
#print axioms AncientKRF.Paper.RealClose
#check AncientKRF.Paper.KahlerClose
#print axioms AncientKRF.Paper.KahlerClose
#check AncientKRF.Paper.KahlerClose.real
#print axioms AncientKRF.Paper.KahlerClose.real
#check AncientKRF.Paper.PointedComparison.sum_error
#print axioms AncientKRF.Paper.PointedComparison.sum_error
#check AncientKRF.Paper.PointedComparison.derivative
#print axioms AncientKRF.Paper.PointedComparison.derivative
#check AncientKRF.Paper.PointedComparison.quadratic
#print axioms AncientKRF.Paper.PointedComparison.quadratic
#check AncientKRF.Paper.PointedComparison.forward_ball
#print axioms AncientKRF.Paper.PointedComparison.forward_ball
#check AncientKRF.Paper.PointedComparison.inverse_ball
#print axioms AncientKRF.Paper.PointedComparison.inverse_ball
#check AncientKRF.Paper.Atlas.lifted_injection
#print axioms AncientKRF.Paper.Atlas.lifted_injection
#check AncientKRF.Paper.ChartWindow.lift
#print axioms AncientKRF.Paper.ChartWindow.lift
#check AncientKRF.Paper.chartTolerance_pos
#print axioms AncientKRF.Paper.chartTolerance_pos
#check AncientKRF.Paper.remark_2_14
#print axioms AncientKRF.Paper.remark_2_14
#check AncientKRF.Paper.remark_2_14_both
#print axioms AncientKRF.Paper.remark_2_14_both
#check AncientKRF.Paper.RealFactor.D_sq
#print axioms AncientKRF.Paper.RealFactor.D_sq
#check AncientKRF.Paper.RealFactor.StripPair.offset
#print axioms AncientKRF.Paper.RealFactor.StripPair.offset
#check AncientKRF.Paper.RealFactor.compact_isometry_of_pairs
#print axioms AncientKRF.Paper.RealFactor.compact_isometry_of_pairs
#check AncientKRF.Paper.RealFactor.Isometric
#print axioms AncientKRF.Paper.RealFactor.Isometric
#check AncientKRF.Paper.RealFactor.isometric_of_strips
#print axioms AncientKRF.Paper.RealFactor.isometric_of_strips
#check AncientKRF.Paper.PointedComparison.stretches
#print axioms AncientKRF.Paper.PointedComparison.stretches
#check AncientKRF.Paper.RealPresentation.lift_distance
#print axioms AncientKRF.Paper.RealPresentation.lift_distance
#check AncientKRF.Paper.StripLift.left_inverse
#print axioms AncientKRF.Paper.StripLift.left_inverse
#check AncientKRF.Paper.StripLift.pair
#print axioms AncientKRF.Paper.StripLift.pair
#check AncientKRF.Paper.strip_threshold
#print axioms AncientKRF.Paper.strip_threshold
#check AncientKRF.Paper.lemma_2_13_fixed
#print axioms AncientKRF.Paper.lemma_2_13_fixed
#check AncientKRF.Paper.RealFactor.scalar
#print axioms AncientKRF.Paper.RealFactor.scalar
#check AncientKRF.Paper.RealPresentation.scalar
#print axioms AncientKRF.Paper.RealPresentation.scalar
#check AncientKRF.Paper.RealFactor.round_low
#print axioms AncientKRF.Paper.RealFactor.round_low
#check AncientKRF.Paper.RealFactor.isometric_low
#print axioms AncientKRF.Paper.RealFactor.isometric_low
#check AncientKRF.Paper.RealFactor.finite_low
#print axioms AncientKRF.Paper.RealFactor.finite_low
#check AncientKRF.Paper.RealFactor.separate_finite
#print axioms AncientKRF.Paper.RealFactor.separate_finite
#check AncientKRF.Paper.uniform_factor_error
#print axioms AncientKRF.Paper.uniform_factor_error
#check AncientKRF.Paper.lemma_2_13_of_finite_factors
#print axioms AncientKRF.Paper.lemma_2_13_of_finite_factors
#check AncientKRF.Paper.lemma_2_13_low_factors
#print axioms AncientKRF.Paper.lemma_2_13_low_factors
#check AncientKRF.Paper.lemma_2_13_low
#print axioms AncientKRF.Paper.lemma_2_13_low
#check AncientKRF.Paper.FlatTest.threshold
#print axioms AncientKRF.Paper.FlatTest.threshold
#check AncientKRF.Paper.RealFactor.StripPair.fits
#print axioms AncientKRF.Paper.RealFactor.StripPair.fits
#check AncientKRF.Paper.lemma_2_13_dimension
#print axioms AncientKRF.Paper.lemma_2_13_dimension
#check AncientKRF.Paper.lemma_2_13_one_low
#print axioms AncientKRF.Paper.lemma_2_13_one_low
#check AncientKRF.Paper.close_model_scalar
#print axioms AncientKRF.Paper.close_model_scalar
#check AncientKRF.Paper.top_generator
#print axioms AncientKRF.Paper.top_generator
#check AncientKRF.Paper.not_contractible_compact
#print axioms AncientKRF.Paper.not_contractible_compact
#check AncientKRF.Paper.ShrinkCover.essential
#print axioms AncientKRF.Paper.ShrinkCover.essential
#check AncientKRF.Paper.RealPresentation.essential
#print axioms AncientKRF.Paper.RealPresentation.essential
#check AncientKRF.Paper.CompactShrink.diameter_of_scalar_bound
#print axioms AncientKRF.Paper.CompactShrink.diameter_of_scalar_bound
#check AncientKRF.Paper.Soul.eventually_vanishes
#print axioms AncientKRF.Paper.Soul.eventually_vanishes
#check AncientKRF.Paper.Soul.move_to_slice
#print axioms AncientKRF.Paper.Soul.move_to_slice
#check AncientKRF.Paper.Soul.core_of_seed
#print axioms AncientKRF.Paper.Soul.core_of_seed
#check AncientKRF.Paper.Soul.survives_on_sequence
#print axioms AncientKRF.Paper.Soul.survives_on_sequence
#check AncientKRF.Paper.Soul.eventually_move
#print axioms AncientKRF.Paper.Soul.eventually_move
#check AncientKRF.Paper.Soul.windows
#print axioms AncientKRF.Paper.Soul.windows
#check AncientKRF.Paper.Soul.vanish_late
#print axioms AncientKRF.Paper.Soul.vanish_late
#check AncientKRF.Paper.flat_of_contractible
#print axioms AncientKRF.Paper.flat_of_contractible
#check AncientKRF.Paper.theorem_2_15_contractible
#print axioms AncientKRF.Paper.theorem_2_15_contractible
#check AncientKRF.Paper.theorem_1_2_contractible
#print axioms AncientKRF.Paper.theorem_1_2_contractible
#check AncientKRF.Paper.RealKappa.null_plane
#print axioms AncientKRF.Paper.RealKappa.null_plane
#check AncientKRF.Paper.DimensionThree.real_solution
#print axioms AncientKRF.Paper.DimensionThree.real_solution
#check AncientKRF.Paper.DimensionThree.cylinder
#print axioms AncientKRF.Paper.DimensionThree.cylinder
#check AncientKRF.Paper.DimensionThree.noncompact
#print axioms AncientKRF.Paper.DimensionThree.noncompact
#check AncientKRF.Paper.theorem_1_2_noncompact_le_three
#print axioms AncientKRF.Paper.theorem_1_2_noncompact_le_three
#check AncientKRF.Paper.theorem_2_15_le_three
#print axioms AncientKRF.Paper.theorem_2_15_le_three
#check AncientKRF.Paper.pinched_before
#print axioms AncientKRF.Paper.pinched_before
#check AncientKRF.Paper.RicciShrinker.of_einstein
#print axioms AncientKRF.Paper.RicciShrinker.of_einstein
#check AncientKRF.Paper.DimensionThree.profile
#print axioms AncientKRF.Paper.DimensionThree.profile
#check AncientKRF.Paper.DimensionThree.compact_simply
#print axioms AncientKRF.Paper.DimensionThree.compact_simply
#check AncientKRF.Paper.theorem_2_10_le_three
#print axioms AncientKRF.Paper.theorem_2_10_le_three
#check AncientKRF.Paper.theorem_1_2_le_three
#print axioms AncientKRF.Paper.theorem_1_2_le_three
#check AncientKRF.Paper.PIC2.of_operator
#print axioms AncientKRF.Paper.PIC2.of_operator
#check AncientKRF.Paper.weakPIC2_le_three
#print axioms AncientKRF.Paper.weakPIC2_le_three
#check AncientKRF.Paper.WeakPIC.orthogonalBK
#print axioms AncientKRF.Paper.WeakPIC.orthogonalBK
#check AncientKRF.Paper.classification_le_three
#print axioms AncientKRF.Paper.classification_le_three
#check AncientKRF.Paper.corollary_2_16_le_three
#print axioms AncientKRF.Paper.corollary_2_16_le_three
#check AncientKRF.Paper.kahler_low
#print axioms AncientKRF.Paper.kahler_low
#check AncientKRF.Paper.corollary_3_17_low
#print axioms AncientKRF.Paper.corollary_3_17_low
#check AncientKRF.Paper.InKahlerModels
#print axioms AncientKRF.Paper.InKahlerModels
#check AncientKRF.Paper.KahlerPresentation.scalar_constant
#print axioms AncientKRF.Paper.KahlerPresentation.scalar_constant
#check AncientKRF.Paper.KahlerData.model_of_normalized
#print axioms AncientKRF.Paper.KahlerData.model_of_normalized
#check AncientKRF.Paper.KahlerPresentation.noncollapsed
#print axioms AncientKRF.Paper.KahlerPresentation.noncollapsed
#check AncientKRF.Paper.AffineEvolution.positive
#print axioms AncientKRF.Paper.AffineEvolution.positive
#check AncientKRF.Paper.KahlerPresentation.positive
#print axioms AncientKRF.Paper.KahlerPresentation.positive
#check AncientKRF.Paper.einstein_diameter
#print axioms AncientKRF.Paper.einstein_diameter
#check AncientKRF.Paper.leaf_diameter
#print axioms AncientKRF.Paper.leaf_diameter
#check AncientKRF.Paper.max_factor_scalar
#print axioms AncientKRF.Paper.max_factor_scalar
#check AncientKRF.Paper.lemma_3_6
#print axioms AncientKRF.Paper.lemma_3_6
#check AncientKRF.Paper.model_tube_inner
#print axioms AncientKRF.Paper.model_tube_inner
#check AncientKRF.Paper.PointedComparison.leafMap_point
#print axioms AncientKRF.Paper.PointedComparison.leafMap_point
#check AncientKRF.Paper.lemma_3_9_homology
#print axioms AncientKRF.Paper.lemma_3_9_homology
#check AncientKRF.Paper.PointedComparison.kahler_pair
#print axioms AncientKRF.Paper.PointedComparison.kahler_pair
#check AncientKRF.Paper.FormPower.power_eval
#print axioms AncientKRF.Paper.FormPower.power_eval
#check AncientKRF.Paper.FormPower.Paired.power_eq_one
#print axioms AncientKRF.Paper.FormPower.Paired.power_eq_one
#check AncientKRF.Paper.FormPower.form_power_frame
#print axioms AncientKRF.Paper.FormPower.form_power_frame
#check AncientKRF.Paper.FormPower.density_eq
#print axioms AncientKRF.Paper.FormPower.density_eq
#check AncientKRF.Paper.FormPower.density_continuous
#print axioms AncientKRF.Paper.FormPower.density_continuous
#check AncientKRF.Paper.FormPower.period_scale
#print axioms AncientKRF.Paper.FormPower.period_scale
#check AncientKRF.Paper.FormPower.period_estimate
#print axioms AncientKRF.Paper.FormPower.period_estimate
#check AncientKRF.Paper.LeafProduct.Einstein.normalized
#print axioms AncientKRF.Paper.LeafProduct.Einstein.normalized
#check AncientKRF.Paper.PointedComparison.sheet_estimate
#print axioms AncientKRF.Paper.PointedComparison.sheet_estimate
#check AncientKRF.Paper.leafThreshold_pos
#print axioms AncientKRF.Paper.leafThreshold_pos
#check AncientKRF.Paper.lemma_3_8
#print axioms AncientKRF.Paper.lemma_3_8
#check AncientKRF.Paper.PeriodBand.compare
#print axioms AncientKRF.Paper.PeriodBand.compare
#check AncientKRF.Paper.FactorPeriods.Tracked.step
#print axioms AncientKRF.Paper.FactorPeriods.Tracked.step
#check AncientKRF.Paper.FactorPeriods.Tracked.bound
#print axioms AncientKRF.Paper.FactorPeriods.Tracked.bound
#check AncientKRF.Paper.period_path
#print axioms AncientKRF.Paper.period_path
#check AncientKRF.Paper.crossing_set
#print axioms AncientKRF.Paper.crossing_set
#check AncientKRF.Paper.MarkedChart.estimates
#print axioms AncientKRF.Paper.MarkedChart.estimates
#check AncientKRF.Paper.MarkedChart.SameMetric.volume
#print axioms AncientKRF.Paper.MarkedChart.SameMetric.volume
#check AncientKRF.Paper.OverlapAtlas.periods
#print axioms AncientKRF.Paper.OverlapAtlas.periods
#check AncientKRF.Paper.UniformMatches.constants
#print axioms AncientKRF.Paper.UniformMatches.constants
#check AncientKRF.Paper.proposition_3_12_of_matches
#print axioms AncientKRF.Paper.proposition_3_12_of_matches
#check AncientKRF.Paper.theorem_3_13_of_matches
#print axioms AncientKRF.Paper.theorem_3_13_of_matches
#check AncientKRF.Paper.InKahlerModels.min_dim
#print axioms AncientKRF.Paper.InKahlerModels.min_dim
#check AncientKRF.Paper.HighModels.low
#print axioms AncientKRF.Paper.HighModels.low
#check AncientKRF.Paper.uniformMatches_low
#print axioms AncientKRF.Paper.uniformMatches_low
#check AncientKRF.Paper.FormPower.flux_change
#print axioms AncientKRF.Paper.FormPower.flux_change
#check AncientKRF.Paper.FormPower.variation_sum
#print axioms AncientKRF.Paper.FormPower.variation_sum
#check AncientKRF.Paper.FormPower.Along.deriv_form
#print axioms AncientKRF.Paper.FormPower.Along.deriv_form
#check AncientKRF.Paper.FormPower.deriv_power_along
#print axioms AncientKRF.Paper.FormPower.deriv_power_along
#check AncientKRF.Paper.FormPower.normal_frame
#print axioms AncientKRF.Paper.FormPower.normal_frame
#check AncientKRF.Paper.FormPower.prescribed_gradient
#print axioms AncientKRF.Paper.FormPower.prescribed_gradient
#check AncientKRF.Paper.FormPower.push_symm
#print axioms AncientKRF.Paper.FormPower.push_symm
#check AncientKRF.Paper.FormPower.current_smooth
#print axioms AncientKRF.Paper.FormPower.current_smooth
#check AncientKRF.Paper.FormPower.div_variation
#print axioms AncientKRF.Paper.FormPower.div_variation
#check AncientKRF.Paper.FormPower.deriv_velocity
#print axioms AncientKRF.Paper.FormPower.deriv_velocity
#check AncientKRF.Paper.FormPower.profile_time
#print axioms AncientKRF.Paper.FormPower.profile_time
#check AncientKRF.Paper.FormPower.time_integral
#print axioms AncientKRF.Paper.FormPower.time_integral
#check AncientKRF.Paper.FormPower.period_homotopy
#print axioms AncientKRF.Paper.FormPower.period_homotopy
#check AncientKRF.Paper.constant_on_arcs
#print axioms AncientKRF.Paper.constant_on_arcs
#check AncientKRF.Paper.PointedComparison.sheet_period_region
#print axioms AncientKRF.Paper.PointedComparison.sheet_period_region
#check AncientKRF.Paper.lemma_3_9
#print axioms AncientKRF.Paper.lemma_3_9
#check AncientKRF.Paper.FormPower.Oriented.period_comp
#print axioms AncientKRF.Paper.FormPower.Oriented.period_comp
#check AncientKRF.Paper.ShortArc.NormalData.smooth_log
#print axioms AncientKRF.Paper.ShortArc.NormalData.smooth_log
#check AncientKRF.Paper.ShortArc.from_bounds
#print axioms AncientKRF.Paper.ShortArc.from_bounds
#check AncientKRF.Paper.ShortArc.bounded_models
#print axioms AncientKRF.Paper.ShortArc.bounded_models
#check AncientKRF.Paper.InKahlerModels.ricci
#print axioms AncientKRF.Paper.InKahlerModels.ricci
#check AncientKRF.Paper.MarkedChart.Leaf.buffer
#print axioms AncientKRF.Paper.MarkedChart.Leaf.buffer
#check AncientKRF.Paper.MarkedChart.NearMatch.same_period
#print axioms AncientKRF.Paper.MarkedChart.NearMatch.same_period
#check AncientKRF.Paper.MarkedChart.NearMatch.all_leaves
#print axioms AncientKRF.Paper.MarkedChart.NearMatch.all_leaves
#check AncientKRF.Paper.InKahlerModels.parallel
#print axioms AncientKRF.Paper.InKahlerModels.parallel
#check AncientKRF.Paper.CurvatureTrace.parallel_action
#print axioms AncientKRF.Paper.CurvatureTrace.parallel_action
#check AncientKRF.Paper.CurvatureTrace.trace_action
#print axioms AncientKRF.Paper.CurvatureTrace.trace_action
#check AncientKRF.Paper.CurvatureTrace.action_bound
#print axioms AncientKRF.Paper.CurvatureTrace.action_bound
#check AncientKRF.Paper.CurvatureTrace.pointwise
#print axioms AncientKRF.Paper.CurvatureTrace.pointwise
#check AncientKRF.Paper.InKahlerModels.bound
#print axioms AncientKRF.Paper.InKahlerModels.bound
#check AncientKRF.Paper.ShortArc.normal_models
#print axioms AncientKRF.Paper.ShortArc.normal_models
#check AncientKRF.Paper.lemma_3_11
#print axioms AncientKRF.Paper.lemma_3_11
#check AncientKRF.Paper.ApproximateMatches.uniform
#print axioms AncientKRF.Paper.ApproximateMatches.uniform
#check AncientKRF.Paper.CurvatureTrace.sectional
#print axioms AncientKRF.Paper.CurvatureTrace.sectional
#check AncientKRF.Paper.CurvatureTrace.bisectional
#print axioms AncientKRF.Paper.CurvatureTrace.bisectional
#check AncientKRF.Paper.InKahlerModels.bk
#print axioms AncientKRF.Paper.InKahlerModels.bk
#check AncientKRF.Paper.InKahlerModels.canonical
#print axioms AncientKRF.Paper.InKahlerModels.canonical
#check AncientKRF.Paper.KahlerSequence.extract
#print axioms AncientKRF.Paper.KahlerSequence.extract
#check AncientKRF.Paper.FlowExtraction.solution
#print axioms AncientKRF.Paper.FlowExtraction.solution
#check AncientKRF.Paper.FlowExtraction.structures
#print axioms AncientKRF.Paper.FlowExtraction.structures
#check AncientKRF.Paper.PointedModel.limit_mem
#print axioms AncientKRF.Paper.PointedModel.limit_mem
#check AncientKRF.Paper.lemma_3_5_pointed
#print axioms AncientKRF.Paper.lemma_3_5_pointed
#check AncientKRF.Paper.CompactBlock.split
#print axioms AncientKRF.Paper.CompactBlock.split
#check AncientKRF.Paper.CompactBlock.decomposes
#print axioms AncientKRF.Paper.CompactBlock.decomposes
#check AncientKRF.Paper.CompactBlock.einstein
#print axioms AncientKRF.Paper.CompactBlock.einstein
#check AncientKRF.Paper.InKahlerModels.decomposition
#print axioms AncientKRF.Paper.InKahlerModels.decomposition
#check AncientKRF.Paper.InKahlerModels.marking
#print axioms AncientKRF.Paper.InKahlerModels.marking
#check AncientKRF.Paper.ProductMarking.irreducible
#print axioms AncientKRF.Paper.ProductMarking.irreducible
#check AncientKRF.Paper.MarkedFactors.maximal_diameter
#print axioms AncientKRF.Paper.MarkedFactors.maximal_diameter
#check AncientKRF.Paper.ModelChart.mark
#print axioms AncientKRF.Paper.ModelChart.mark
#check AncientKRF.Paper.OverlapMatching.uniform
#print axioms AncientKRF.Paper.OverlapMatching.uniform
#check AncientKRF.Paper.uniform_factor_noncollapse
#print axioms AncientKRF.Paper.uniform_factor_noncollapse
#check AncientKRF.Paper.FlowExtraction.einstein
#print axioms AncientKRF.Paper.FlowExtraction.einstein
#check AncientKRF.Paper.FlowExtraction.compact
#print axioms AncientKRF.Paper.FlowExtraction.compact
#check AncientKRF.Paper.FlowExtraction.euclidean
#print axioms AncientKRF.Paper.FlowExtraction.euclidean
#check AncientKRF.Paper.PointedFactor.Convergence.entire
#print axioms AncientKRF.Paper.PointedFactor.Convergence.entire
#check AncientKRF.Paper.PointedFactor.simultaneous
#print axioms AncientKRF.Paper.PointedFactor.simultaneous
#check AncientKRF.Paper.marked_noncollapse
#print axioms AncientKRF.Paper.marked_noncollapse
#check AncientKRF.Paper.lemma_3_5_factorwise
#print axioms AncientKRF.Paper.lemma_3_5_factorwise
#check AncientKRF.Paper.lemma_3_5_extraction
#print axioms AncientKRF.Paper.lemma_3_5_extraction
#check AncientKRF.Paper.Factorwise.scales
#print axioms AncientKRF.Paper.Factorwise.scales
#check AncientKRF.Paper.Factorwise.sum
#print axioms AncientKRF.Paper.Factorwise.sum
#check AncientKRF.Paper.Factorwise.top_positive
#print axioms AncientKRF.Paper.Factorwise.top_positive
#check AncientKRF.Paper.Factorwise.flat
#print axioms AncientKRF.Paper.Factorwise.flat
#check AncientKRF.Paper.Factorwise.large
#print axioms AncientKRF.Paper.Factorwise.large
#check AncientKRF.Paper.ProductMarking.coordinates
#print axioms AncientKRF.Paper.ProductMarking.coordinates
#check AncientKRF.Paper.Factorwise.productChart
#print axioms AncientKRF.Paper.Factorwise.productChart
#check AncientKRF.Paper.Factorwise.entire
#print axioms AncientKRF.Paper.Factorwise.entire
#check AncientKRF.Paper.Factorwise.product_pullbacks
#print axioms AncientKRF.Paper.Factorwise.product_pullbacks
#check AncientKRF.Paper.Factorwise.split_limit
#print axioms AncientKRF.Paper.Factorwise.split_limit
#check AncientKRF.Paper.Factorwise.smooth_product
#print axioms AncientKRF.Paper.Factorwise.smooth_product
#check AncientKRF.Paper.lemma_3_5_marked
#print axioms AncientKRF.Paper.lemma_3_5_marked
#check AncientKRF.Paper.lemma_3_5
#print axioms AncientKRF.Paper.lemma_3_5
#check AncientKRF.Paper.jet_scalar
#print axioms AncientKRF.Paper.jet_scalar
#check AncientKRF.Paper.ModelChart.scale_estimate
#print axioms AncientKRF.Paper.ModelChart.scale_estimate
#check AncientKRF.Paper.MarkedChart.overlap_scales
#print axioms AncientKRF.Paper.MarkedChart.overlap_scales
#check AncientKRF.Paper.MarkedChart.overlap_balls
#print axioms AncientKRF.Paper.MarkedChart.overlap_balls
#check AncientKRF.Paper.MarkedChart.transition_domain
#print axioms AncientKRF.Paper.MarkedChart.transition_domain
#check AncientKRF.Paper.MarkedChart.transition_two_sided
#print axioms AncientKRF.Paper.MarkedChart.transition_two_sided
#check AncientKRF.Paper.Overlap.distortion_tends
#print axioms AncientKRF.Paper.Overlap.distortion_tends
#check AncientKRF.Paper.Overlap.Sequence.control
#print axioms AncientKRF.Paper.Overlap.Sequence.control
#check AncientKRF.Paper.Overlap.Sequence.products
#print axioms AncientKRF.Paper.Overlap.Sequence.products
#check AncientKRF.Paper.Overlap.uniform
#print axioms AncientKRF.Paper.Overlap.uniform
#check AncientKRF.Paper.Rigidity.SymmetricData.stabilizer
#print axioms AncientKRF.Paper.Rigidity.SymmetricData.stabilizer
#check AncientKRF.Paper.Rigidity.Algebraic.zero_of_ricci
#print axioms AncientKRF.Paper.Rigidity.Algebraic.zero_of_ricci
#check AncientKRF.Paper.Rigidity.SymmetricData.normal_zero
#print axioms AncientKRF.Paper.Rigidity.SymmetricData.normal_zero
#check AncientKRF.Paper.Rigidity.SymmetricData.normal_isolated
#print axioms AncientKRF.Paper.Rigidity.SymmetricData.normal_isolated
#check AncientKRF.Paper.Rigidity.SymmetricData.local_rigidity
#print axioms AncientKRF.Paper.Rigidity.SymmetricData.local_rigidity
#check AncientKRF.Paper.Rigidity.SymmetricData.unitary_rigidity
#print axioms AncientKRF.Paper.Rigidity.SymmetricData.unitary_rigidity
#check AncientKRF.Paper.Rigidity.finite_curvature
#print axioms AncientKRF.Paper.Rigidity.finite_curvature
#check AncientKRF.Paper.Cross.cartan
#print axioms AncientKRF.Paper.Cross.cartan
#check AncientKRF.Paper.Cross.kahler_cartan
#print axioms AncientKRF.Paper.Cross.kahler_cartan
#check AncientKRF.Paper.RealFactor.finite_up_to
#print axioms AncientKRF.Paper.RealFactor.finite_up_to
#check AncientKRF.Paper.lemma_2_13
#print axioms AncientKRF.Paper.lemma_2_13
#check AncientKRF.Paper.PointedFactor.simple
#print axioms AncientKRF.Paper.PointedFactor.simple
#check AncientKRF.Paper.MarkedFactors.simple
#print axioms AncientKRF.Paper.MarkedFactors.simple
#check AncientKRF.Paper.Rigidity.Block.select
#print axioms AncientKRF.Paper.Rigidity.Block.select
#check AncientKRF.Paper.PointedFactor.finite_types
#print axioms AncientKRF.Paper.PointedFactor.finite_types
#check AncientKRF.Paper.Overlap.Sequence.rigid_pair
#print axioms AncientKRF.Paper.Overlap.Sequence.rigid_pair
#check AncientKRF.Paper.PointedFactor.identification_of_projection
#print axioms AncientKRF.Paper.PointedFactor.identification_of_projection
#check AncientKRF.Paper.Aligned.Components.assign
#print axioms AncientKRF.Paper.Aligned.Components.assign
#check AncientKRF.Paper.Aligned.Assignment.ratios
#print axioms AncientKRF.Paper.Aligned.Assignment.ratios
#check AncientKRF.Paper.FormPower.oriented_homothety
#print axioms AncientKRF.Paper.FormPower.oriented_homothety
#check AncientKRF.Paper.MarkedChart.match_factorAt
#print axioms AncientKRF.Paper.MarkedChart.match_factorAt
#check AncientKRF.Paper.ProductMarking.curv_parts
#print axioms AncientKRF.Paper.ProductMarking.curv_parts
#check AncientKRF.Paper.LeafFrame.projection
#print axioms AncientKRF.Paper.LeafFrame.projection
#check AncientKRF.Paper.LeafFrame.inclusion
#print axioms AncientKRF.Paper.LeafFrame.inclusion
#check AncientKRF.Paper.LeafFrame.mixed
#print axioms AncientKRF.Paper.LeafFrame.mixed
#check AncientKRF.Paper.ModelChart.jet_curv
#print axioms AncientKRF.Paper.ModelChart.jet_curv
#check AncientKRF.Paper.ModelChart.T_curv
#print axioms AncientKRF.Paper.ModelChart.T_curv
#check AncientKRF.Paper.PointedComparison.complex_weight
#print axioms AncientKRF.Paper.PointedComparison.complex_weight
#check AncientKRF.Paper.Overlap.Interior.related
#print axioms AncientKRF.Paper.Overlap.Interior.related
#check AncientKRF.Paper.Overlap.Interior.rigid
#print axioms AncientKRF.Paper.Overlap.Interior.rigid
#check AncientKRF.Paper.Rigidity.Jet.component_transfer
#print axioms AncientKRF.Paper.Rigidity.Jet.component_transfer
#check AncientKRF.Paper.Rigidity.Jet.mixed_limit
#print axioms AncientKRF.Paper.Rigidity.Jet.mixed_limit
#check AncientKRF.Paper.Rigidity.Jet.hol_limit
#print axioms AncientKRF.Paper.Rigidity.Jet.hol_limit
#check AncientKRF.Paper.Overlap.ChartPoint.survives
#print axioms AncientKRF.Paper.Overlap.ChartPoint.survives
#check AncientKRF.Paper.Overlap.ChartPoint.assignment
#print axioms AncientKRF.Paper.Overlap.ChartPoint.assignment
#check AncientKRF.Paper.Overlap.Interior.good_eventually
#print axioms AncientKRF.Paper.Overlap.Interior.good_eventually
#check AncientKRF.Paper.Overlap.Interior.Sheet.propagate
#print axioms AncientKRF.Paper.Overlap.Interior.Sheet.propagate
#check AncientKRF.Paper.Overlap.Interior.Sheet.diffeo
#print axioms AncientKRF.Paper.Overlap.Interior.Sheet.diffeo
#check AncientKRF.Paper.Overlap.Interior.Sheet.oriented
#print axioms AncientKRF.Paper.Overlap.Interior.Sheet.oriented
#check AncientKRF.Paper.Overlap.Interior.Sheet.close
#print axioms AncientKRF.Paper.Overlap.Interior.Sheet.close
#check AncientKRF.Paper.Overlap.Pair.matching
#print axioms AncientKRF.Paper.Overlap.Pair.matching
#check AncientKRF.Paper.lemma_3_10
#print axioms AncientKRF.Paper.lemma_3_10
#check AncientKRF.Paper.proposition_3_12
#print axioms AncientKRF.Paper.proposition_3_12
#check AncientKRF.Paper.theorem_3_13
#print axioms AncientKRF.Paper.theorem_3_13
#check AncientKRF.Paper.FiniteKahler.interior_bound
#print axioms AncientKRF.Paper.FiniteKahler.interior_bound
#check AncientKRF.Paper.WindowExtraction.model
#print axioms AncientKRF.Paper.WindowExtraction.model
#check AncientKRF.Paper.WindowExtraction.uniform_scalar
#print axioms AncientKRF.Paper.WindowExtraction.uniform_scalar
#check AncientKRF.Paper.FiniteKahler.persistence
#print axioms AncientKRF.Paper.FiniteKahler.persistence
#check AncientKRF.Paper.WindowExtraction.comparison
#print axioms AncientKRF.Paper.WindowExtraction.comparison
#check AncientKRF.Paper.FiniteKahler.chart_index
#print axioms AncientKRF.Paper.FiniteKahler.chart_index
#check AncientKRF.Paper.FiniteKahler.slice_lower
#print axioms AncientKRF.Paper.FiniteKahler.slice_lower
#check AncientKRF.Paper.FiniteKahler.before_terminal
#print axioms AncientKRF.Paper.FiniteKahler.before_terminal
#check AncientKRF.Paper.FiniteKahler.to_terminal
#print axioms AncientKRF.Paper.FiniteKahler.to_terminal
#check AncientKRF.Paper.WindowExtraction.canonical
#print axioms AncientKRF.Paper.WindowExtraction.canonical
#check AncientKRF.Paper.FiniteKahler.high_canonical
#print axioms AncientKRF.Paper.FiniteKahler.high_canonical
#check AncientKRF.Paper.canonical_ball
#print axioms AncientKRF.Paper.canonical_ball
#check AncientKRF.Paper.theorem_3_15
#print axioms AncientKRF.Paper.theorem_3_15
#check AncientKRF.Paper.relative_bishop
#print axioms AncientKRF.Paper.relative_bishop
#check AncientKRF.Paper.quarter_center
#print axioms AncientKRF.Paper.quarter_center
#check AncientKRF.Paper.compact_upper_support
#print axioms AncientKRF.Paper.compact_upper_support
#check AncientKRF.Volume.pass_growth
#print axioms AncientKRF.Volume.pass_growth
#check AncientKRF.Paper.KahlerData.no_growth
#print axioms AncientKRF.Paper.KahlerData.no_growth
#check AncientKRF.Paper.WindowSequence.no_growth
#print axioms AncientKRF.Paper.WindowSequence.no_growth
#check AncientKRF.Paper.GrowthCylinder.obstruction
#print axioms AncientKRF.Paper.GrowthCylinder.obstruction
#check AncientKRF.Paper.UnitFlow.typeI
#print axioms AncientKRF.Paper.UnitFlow.typeI
#check AncientKRF.Paper.UnitFlow.improve
#print axioms AncientKRF.Paper.UnitFlow.improve
#check AncientKRF.Paper.UnitFlow.estimate
#print axioms AncientKRF.Paper.UnitFlow.estimate
#check AncientKRF.Paper.lemma_3_14
#print axioms AncientKRF.Paper.lemma_3_14
#check AncientKRF.Paper.Orthogonal.Contact.anti_nonnegative
#print axioms AncientKRF.Paper.Orthogonal.Contact.anti_nonnegative
#check AncientKRF.Paper.Orthogonal.positive_square
#print axioms AncientKRF.Paper.Orthogonal.positive_square
#check AncientKRF.Paper.Orthogonal.anti_lower
#print axioms AncientKRF.Paper.Orthogonal.anti_lower
#check AncientKRF.Paper.Orthogonal.reaction
#print axioms AncientKRF.Paper.Orthogonal.reaction
#check AncientKRF.Paper.Orthogonal.no_contact
#print axioms AncientKRF.Paper.Orthogonal.no_contact
#check AncientKRF.Paper.Orthogonal.window_exists
#print axioms AncientKRF.Paper.Orthogonal.window_exists
#check AncientKRF.Paper.Orthogonal.center_estimate
#print axioms AncientKRF.Paper.Orthogonal.center_estimate
#check AncientKRF.Paper.OrthogonalBK.bk
#print axioms AncientKRF.Paper.OrthogonalBK.bk
#check AncientKRF.Paper.corollary_3_17
#print axioms AncientKRF.Paper.corollary_3_17
#check AncientKRF.Paper.Conjugacy.Expansion.local_conjugacy
#print axioms AncientKRF.Paper.Conjugacy.Expansion.local_conjugacy
#check AncientKRF.Paper.Conjugacy.FiniteActions.bounded
#print axioms AncientKRF.Paper.Conjugacy.FiniteActions.bounded
#check AncientKRF.Paper.Conjugacy.Linear.expansion
#print axioms AncientKRF.Paper.Conjugacy.Linear.expansion
#check AncientKRF.Paper.Conjugacy.Motion.Kernel.expansion
#print axioms AncientKRF.Paper.Conjugacy.Motion.Kernel.expansion
#check AncientKRF.Paper.Conjugacy.Motion.finite_isometry_actions
#print axioms AncientKRF.Paper.Conjugacy.Motion.finite_isometry_actions
#check AncientKRF.Paper.RealFactor.rotations_finite_actions
#print axioms AncientKRF.Paper.RealFactor.rotations_finite_actions
#check AncientKRF.Paper.RealFactor.D_sq_eq
#print axioms AncientKRF.Paper.RealFactor.D_sq_eq
#check AncientKRF.Paper.RealPresentation.centered
#print axioms AncientKRF.Paper.RealPresentation.centered
#check AncientKRF.Paper.ModelProjection.isometric
#print axioms AncientKRF.Paper.ModelProjection.isometric
#check AncientKRF.Paper.RealModel.labels
#print axioms AncientKRF.Paper.RealModel.labels
#check AncientKRF.Paper.lemma_2_6
#print axioms AncientKRF.Paper.lemma_2_6
#check AncientKRF.Paper.Frequency.parallel_past
#print axioms AncientKRF.Paper.Frequency.parallel_past
#check AncientKRF.Paper.SymmetricCover.parallel
#print axioms AncientKRF.Paper.SymmetricCover.parallel
#check AncientKRF.Paper.RealKappa.parallel_past
#print axioms AncientKRF.Paper.RealKappa.parallel_past
#check AncientKRF.Paper.RealKappa.typeI_of_parallel
#print axioms AncientKRF.Paper.RealKappa.typeI_of_parallel
#check AncientKRF.Paper.lemma_2_11
#print axioms AncientKRF.Paper.lemma_2_11
#check AncientKRF.Paper.SymmetricCover.terminal_deck_order
#print axioms AncientKRF.Paper.SymmetricCover.terminal_deck_order
#check AncientKRF.Paper.connection_eq_of_parallel
#print axioms AncientKRF.Paper.connection_eq_of_parallel
#check AncientKRF.Paper.RealKappa.affine_of_parallel
#print axioms AncientKRF.Paper.RealKappa.affine_of_parallel
#check AncientKRF.Paper.SymmetricCover.flow
#print axioms AncientKRF.Paper.SymmetricCover.flow
#check AncientKRF.Paper.RealKappa.flow_iff_terminal
#print axioms AncientKRF.Paper.RealKappa.flow_iff_terminal
#check AncientKRF.Paper.splitting_of_parallel
#print axioms AncientKRF.Paper.splitting_of_parallel
#check AncientKRF.Paper.symmetric_cover_of_parallel
#print axioms AncientKRF.Paper.symmetric_cover_of_parallel
#check AncientKRF.Paper.RealKappa.flow_iff_parallel
#print axioms AncientKRF.Paper.RealKappa.flow_iff_parallel
#check AncientKRF.Paper.CompactShrink.einstein_of_constant
#print axioms AncientKRF.Paper.CompactShrink.einstein_of_constant
#check AncientKRF.Paper.RicciShrinker.centered_iff_parallel
#print axioms AncientKRF.Paper.RicciShrinker.centered_iff_parallel
#check AncientKRF.Paper.Isotropic.trace_nonneg_on_ranges
#print axioms AncientKRF.Paper.Isotropic.trace_nonneg_on_ranges
#check AncientKRF.Paper.Isotropic.Form.sharp_contact
#print axioms AncientKRF.Paper.Isotropic.Form.sharp_contact
#check AncientKRF.Paper.Isotropic.Form.reaction_contact
#print axioms AncientKRF.Paper.Isotropic.Form.reaction_contact
#check AncientKRF.Paper.Isotropic.frame_reaction
#print axioms AncientKRF.Paper.Isotropic.frame_reaction
#check AncientKRF.Paper.Isotropic.pic2_iff
#print axioms AncientKRF.Paper.Isotropic.pic2_iff
#check AncientKRF.Paper.Isotropic.reaction
#print axioms AncientKRF.Paper.Isotropic.reaction
#check AncientKRF.Paper.Isotropic.no_contact
#print axioms AncientKRF.Paper.Isotropic.no_contact
#check AncientKRF.Paper.Isotropic.center_estimate
#print axioms AncientKRF.Paper.Isotropic.center_estimate
#check AncientKRF.Paper.WeakPIC1.pic2
#print axioms AncientKRF.Paper.WeakPIC1.pic2
#check AncientKRF.Paper.weakPIC1_iff_weakPIC2
#print axioms AncientKRF.Paper.weakPIC1_iff_weakPIC2
#check AncientKRF.Paper.WeakPIC1.realKappa
#print axioms AncientKRF.Paper.WeakPIC1.realKappa
#check AncientKRF.Paper.corollary_2_16_iff_parallel
#print axioms AncientKRF.Paper.corollary_2_16_iff_parallel
#check AncientKRF.Paper.corollary_2_16_kahler
#print axioms AncientKRF.Paper.corollary_2_16_kahler
#check AncientKRF.Paper.corollary_2_16_kahler_lift
#print axioms AncientKRF.Paper.corollary_2_16_kahler_lift
#check AncientKRF.Paper.corollary_2_16_contractible
#print axioms AncientKRF.Paper.corollary_2_16_contractible
#check AncientKRF.Paper.Isotropic.Pinching.strict_reaction
#print axioms AncientKRF.Paper.Isotropic.Pinching.strict_reaction
#check AncientKRF.Paper.Isotropic.Pinching.ricci_floor
#print axioms AncientKRF.Paper.Isotropic.Pinching.ricci_floor
#check AncientKRF.Paper.Isotropic.Deform.maximum
#print axioms AncientKRF.Paper.Isotropic.Deform.maximum
#check AncientKRF.Paper.RicciShrinker.inward
#print axioms AncientKRF.Paper.RicciShrinker.inward
#check AncientKRF.Paper.Isotropic.Deform.shrinker_null
#print axioms AncientKRF.Paper.Isotropic.Deform.shrinker_null
#check AncientKRF.Paper.Isotropic.Deform.Inward.raise
#print axioms AncientKRF.Paper.Isotropic.Deform.Inward.raise
#check AncientKRF.Paper.Isotropic.Deform.Inward.endpoint
#print axioms AncientKRF.Paper.Isotropic.Deform.Inward.endpoint
#check AncientKRF.Paper.CompactShrink.einstein_strict
#print axioms AncientKRF.Paper.CompactShrink.einstein_strict
#check AncientKRF.Paper.Isotropic.Pinching.min_sec_bound
#print axioms AncientKRF.Paper.Isotropic.Pinching.min_sec_bound
#check AncientKRF.Paper.Isotropic.Deform.Inward.round_floor
#print axioms AncientKRF.Paper.Isotropic.Deform.Inward.round_floor
#check AncientKRF.Paper.CompactShrink.round_strict
#print axioms AncientKRF.Paper.CompactShrink.round_strict
#check AncientKRF.Paper.CompactShrink.symmetric_strict
#print axioms AncientKRF.Paper.CompactShrink.symmetric_strict
#check AncientKRF.Paper.ShrinkCover.classify_strict
#print axioms AncientKRF.Paper.ShrinkCover.classify_strict
#check AncientKRF.Paper.lemma_2_3_strict
#print axioms AncientKRF.Paper.lemma_2_3_strict
#check AncientKRF.Paper.compact_slice_nc
#print axioms AncientKRF.Paper.compact_slice_nc
#check AncientKRF.Paper.RicciShrinker.ancient_kahler
#print axioms AncientKRF.Paper.RicciShrinker.ancient_kahler
#check AncientKRF.Paper.RicciShrinker.ancient_nc
#print axioms AncientKRF.Paper.RicciShrinker.ancient_nc
#check AncientKRF.Paper.CompactShrink.kahler_rigidity
#print axioms AncientKRF.Paper.CompactShrink.kahler_rigidity
#check AncientKRF.Paper.ShrinkCover.classify_kahler
#print axioms AncientKRF.Paper.ShrinkCover.classify_kahler
#check AncientKRF.Paper.lemma_2_3_kahler_lift
#print axioms AncientKRF.Paper.lemma_2_3_kahler_lift
#check AncientKRF.Paper.lemma_2_3_kahler
#print axioms AncientKRF.Paper.lemma_2_3_kahler
#check AncientKRF.Paper.CompactShrink.factors
#print axioms AncientKRF.Paper.CompactShrink.factors
#check AncientKRF.Paper.CompactShrink.Split.symmetric
#print axioms AncientKRF.Paper.CompactShrink.Split.symmetric
#check AncientKRF.Paper.CompactShrink.symmetric_reducible
#print axioms AncientKRF.Paper.CompactShrink.symmetric_reducible
#check AncientKRF.Paper.CompactShrink.obstruction
#print axioms AncientKRF.Paper.CompactShrink.obstruction
#check AncientKRF.Paper.lemma_2_3_or_obstruction
#print axioms AncientKRF.Paper.lemma_2_3_or_obstruction
#check AncientKRF.Paper.LimitShrinker.moduli_iff
#print axioms AncientKRF.Paper.LimitShrinker.moduli_iff
#check AncientKRF.Paper.moduliLimit_iff
#print axioms AncientKRF.Paper.moduliLimit_iff
#check AncientKRF.Paper.lemma_2_9_ii_alternative
#print axioms AncientKRF.Paper.lemma_2_9_ii_alternative
#check AncientKRF.Paper.Isotropic.Deform.preserve
#print axioms AncientKRF.Paper.Isotropic.Deform.preserve
#check AncientKRF.Paper.Isotropic.Deform.ancient_endpoint
#print axioms AncientKRF.Paper.Isotropic.Deform.ancient_endpoint
#check AncientKRF.Paper.RicciShrinker.round_model
#print axioms AncientKRF.Paper.RicciShrinker.round_model
#check AncientKRF.Paper.Isotropic.Deform.floor.round_slice
#print axioms AncientKRF.Paper.Isotropic.Deform.floor.round_slice
#check AncientKRF.Paper.round_large_scales
#print axioms AncientKRF.Paper.round_large_scales
#check AncientKRF.Paper.theorem_2_10_strict_limit
#print axioms AncientKRF.Paper.theorem_2_10_strict_limit
#check AncientKRF.Paper.round_profile_of_strict_limit
#print axioms AncientKRF.Paper.round_profile_of_strict_limit
#check AncientKRF.Paper.theorem_2_10_alternative
#print axioms AncientKRF.Paper.theorem_2_10_alternative
#check AncientKRF.Paper.Isotropic.Deform.flow_null_values
#print axioms AncientKRF.Paper.Isotropic.Deform.flow_null_values
#check AncientKRF.Paper.Isotropic.Deform.flow_null
#print axioms AncientKRF.Paper.Isotropic.Deform.flow_null
#check AncientKRF.Paper.Isotropic.Deform.null_second
#print axioms AncientKRF.Paper.Isotropic.Deform.null_second
#check AncientKRF.Paper.Isotropic.Deform.real_flow_null
#print axioms AncientKRF.Paper.Isotropic.Deform.real_flow_null
#check AncientKRF.Paper.Isotropic.Deform.noncompact_null_row
#print axioms AncientKRF.Paper.Isotropic.Deform.noncompact_null_row
#check AncientKRF.Paper.Isotropic.Deform.null_rank
#print axioms AncientKRF.Paper.Isotropic.Deform.null_rank
#check AncientKRF.Paper.Isotropic.Deform.flow_null_rank
#print axioms AncientKRF.Paper.Isotropic.Deform.flow_null_rank
#check AncientKRF.Paper.Isotropic.Deform.shrinker_null_rank
#print axioms AncientKRF.Paper.Isotropic.Deform.shrinker_null_rank
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.relations
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.relations
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.NullRelations.bracket
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.NullRelations.bracket
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.noncompact_proper
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.noncompact_proper
#check AncientKRF.Paper.Isotropic.Deform.common_null
#print axioms AncientKRF.Paper.Isotropic.Deform.common_null
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.null_derivative
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.null_derivative
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.shrinker_null_derivative
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.shrinker_null_derivative
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.derivative_mem
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.derivative_mem
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.noncompact_restricted
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.noncompact_restricted
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.shrinker_restricted
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.shrinker_restricted
#check AncientKRF.Paper.Isotropic.Deform.VerticalBound.reaction
#print axioms AncientKRF.Paper.Isotropic.Deform.VerticalBound.reaction
#check AncientKRF.Paper.Isotropic.Deform.Barrier.peak_derivative
#print axioms AncientKRF.Paper.Isotropic.Deform.Barrier.peak_derivative
#check AncientKRF.Paper.Isotropic.Deform.Barrier.horizontal_contact
#print axioms AncientKRF.Paper.Isotropic.Deform.Barrier.horizontal_contact
#check AncientKRF.Paper.Isotropic.Deform.Barrier.compact_contact
#print axioms AncientKRF.Paper.Isotropic.Deform.Barrier.compact_contact
#check AncientKRF.Paper.Isotropic.Deform.Barrier.Normal.small
#print axioms AncientKRF.Paper.Isotropic.Deform.Barrier.Normal.small
#check AncientKRF.Paper.Isotropic.Deform.Barrier.supported_curve
#print axioms AncientKRF.Paper.Isotropic.Deform.Barrier.supported_curve
#check AncientKRF.Paper.Isotropic.Deform.Barrier.Represents.detect
#print axioms AncientKRF.Paper.Isotropic.Deform.Barrier.Represents.detect
#check AncientKRF.Paper.Isotropic.Deform.Barrier.null_transport
#print axioms AncientKRF.Paper.Isotropic.Deform.Barrier.null_transport
#check AncientKRF.Paper.Isotropic.Deform.flow_parallel_null
#print axioms AncientKRF.Paper.Isotropic.Deform.flow_parallel_null
#check AncientKRF.Paper.Isotropic.Deform.shrinker_parallel_null
#print axioms AncientKRF.Paper.Isotropic.Deform.shrinker_parallel_null
#check AncientKRF.Paper.Isotropic.Deform.ParallelNull.everywhere
#print axioms AncientKRF.Paper.Isotropic.Deform.ParallelNull.everywhere
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.restricted_everywhere
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.restricted_everywhere
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Transport.preserves
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Transport.preserves
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.trace_variation
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.trace_variation
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Rotations.ric_null
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Rotations.ric_null
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Rotations.scalar_zero
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Rotations.scalar_zero
#check AncientKRF.Paper.Isotropic.Deform.flow_rotations_strict
#print axioms AncientKRF.Paper.Isotropic.Deform.flow_rotations_strict
#check AncientKRF.Paper.Isotropic.Deform.shrinker_rotations_strict
#print axioms AncientKRF.Paper.Isotropic.Deform.shrinker_rotations_strict
#check AncientKRF.Paper.CompactShrink.symmetric_rotations
#print axioms AncientKRF.Paper.CompactShrink.symmetric_rotations
#check AncientKRF.Paper.CompactShrink.Obstruction.no_rotations
#print axioms AncientKRF.Paper.CompactShrink.Obstruction.no_rotations
#check AncientKRF.Paper.RealKappa.strict_of_rotations
#print axioms AncientKRF.Paper.RealKappa.strict_of_rotations
#check AncientKRF.Paper.LimitShrinker.strict_of_rotations
#print axioms AncientKRF.Paper.LimitShrinker.strict_of_rotations
#check AncientKRF.Paper.theorem_2_10_rotation_limit
#print axioms AncientKRF.Paper.theorem_2_10_rotation_limit
#check AncientKRF.Paper.no_rotations_of_unclassified
#print axioms AncientKRF.Paper.no_rotations_of_unclassified
#check AncientKRF.Paper.Simons.Family.two_drops
#print axioms AncientKRF.Paper.Simons.Family.two_drops
#check AncientKRF.Paper.Simons.invariance
#print axioms AncientKRF.Paper.Simons.invariance
#check AncientKRF.Paper.Simons.symmetric
#print axioms AncientKRF.Paper.Simons.symmetric
#check AncientKRF.Paper.Simons.Curvature.scalar_ric
#print axioms AncientKRF.Paper.Simons.Curvature.scalar_ric
#check AncientKRF.Paper.Simons.Jet.vanish
#print axioms AncientKRF.Paper.Simons.Jet.vanish
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.RestrictedAction.parallel
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.RestrictedAction.parallel
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.IrreducibleAt.transfer
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.IrreducibleAt.transfer
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.flow_parallel_of_real_null
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.flow_parallel_of_real_null
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.shrinker_parallel_of_real_null
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.shrinker_parallel_of_real_null
#check AncientKRF.Paper.CompactShrink.symmetric_real_null
#print axioms AncientKRF.Paper.CompactShrink.symmetric_real_null
#check AncientKRF.Paper.CompactShrink.Obstruction.positive_of_irreducible
#print axioms AncientKRF.Paper.CompactShrink.Obstruction.positive_of_irreducible
#check AncientKRF.Paper.RealKappa.reducible
#print axioms AncientKRF.Paper.RealKappa.reducible
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.commuting_of_positive
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.commuting_of_positive
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.projection_field
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.projection_field
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Reflects.parallel
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Reflects.parallel
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.parallel_split
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.parallel_split
#check AncientKRF.Paper.CompactShrink.irreducible
#print axioms AncientKRF.Paper.CompactShrink.irreducible
#check AncientKRF.Paper.CompactShrink.Obstruction.positive
#print axioms AncientKRF.Paper.CompactShrink.Obstruction.positive
#check AncientKRF.Paper.CompactShrink.symmetric_of_flat_plane
#print axioms AncientKRF.Paper.CompactShrink.symmetric_of_flat_plane
#check AncientKRF.Paper.WeakPIC2.extends_kernel
#print axioms AncientKRF.Paper.WeakPIC2.extends_kernel
#check AncientKRF.Paper.WeakPIC2.split_null
#print axioms AncientKRF.Paper.WeakPIC2.split_null
#check AncientKRF.Paper.WeakPIC2.positive_compact
#print axioms AncientKRF.Paper.WeakPIC2.positive_compact
#check AncientKRF.Paper.WeakPIC2.parallel_compact_of_plane
#print axioms AncientKRF.Paper.WeakPIC2.parallel_compact_of_plane
#check AncientKRF.Paper.RealKappa.metric_product_of_parallel
#print axioms AncientKRF.Paper.RealKappa.metric_product_of_parallel
#check AncientKRF.Paper.RealKappa.fixed_exchange_of_positive
#print axioms AncientKRF.Paper.RealKappa.fixed_exchange_of_positive
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.kernel_mono
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.kernel_mono
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.fixed_line
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.fixed_line
#check AncientKRF.Paper.RealKappa.fixed_exchange_noncompact
#print axioms AncientKRF.Paper.RealKappa.fixed_exchange_noncompact
#check AncientKRF.Paper.WeakPIC2.inherit_product
#print axioms AncientKRF.Paper.WeakPIC2.inherit_product
#check AncientKRF.Paper.FlowSplit
#print axioms AncientKRF.Paper.FlowSplit
#check AncientKRF.Paper.FlowSplit.product_nc
#print axioms AncientKRF.Paper.FlowSplit.product_nc
#check AncientKRF.Paper.split_of_fixed
#print axioms AncientKRF.Paper.split_of_fixed
#check AncientKRF.Paper.RealKappa.split_noncompact
#print axioms AncientKRF.Paper.RealKappa.split_noncompact
#check AncientKRF.Paper.RealKappa.scaleVolume
#print axioms AncientKRF.Paper.RealKappa.scaleVolume
#check AncientKRF.Paper.FlowSplit.volume
#print axioms AncientKRF.Paper.FlowSplit.volume
#check AncientKRF.ScalarSpread.gradient
#print axioms AncientKRF.ScalarSpread.gradient
#check AncientKRF.ScalarSpread.persistence
#print axioms AncientKRF.ScalarSpread.persistence
#check AncientKRF.ScalarSpread.metric_bound
#print axioms AncientKRF.ScalarSpread.metric_bound
#check AncientKRF.ScalarSpread.balls
#print axioms AncientKRF.ScalarSpread.balls
#check AncientKRF.Paper.ScaleVolume.noncollapsed
#print axioms AncientKRF.Paper.ScaleVolume.noncollapsed
#check AncientKRF.Paper.FlowSplit.kappa
#print axioms AncientKRF.Paper.FlowSplit.kappa
#check AncientKRF.Paper.FlowSplit.parallel
#print axioms AncientKRF.Paper.FlowSplit.parallel
#check AncientKRF.Paper.GlobalSymmetry.later
#print axioms AncientKRF.Paper.GlobalSymmetry.later
#check AncientKRF.Paper.RealLeaf.reduction
#print axioms AncientKRF.Paper.RealLeaf.reduction
#check AncientKRF.Paper.RealLeaf.Obstruction.early_positive
#print axioms AncientKRF.Paper.RealLeaf.Obstruction.early_positive
#check AncientKRF.Paper.RealLeaf.Obstruction.no_complex
#print axioms AncientKRF.Paper.RealLeaf.Obstruction.no_complex
#check AncientKRF.Paper.RealKappa.noncompact_reduction
#print axioms AncientKRF.Paper.RealKappa.noncompact_reduction
#check AncientKRF.Paper.theorem_1_2_alternative
#print axioms AncientKRF.Paper.theorem_1_2_alternative
#check AncientKRF.Paper.corollary_2_16_alternative
#print axioms AncientKRF.Paper.corollary_2_16_alternative
#check AncientKRF.Paper.theorem_1_2_noncompact_le_four
#print axioms AncientKRF.Paper.theorem_1_2_noncompact_le_four
#check AncientKRF.Paper.theorem_2_15_le_four
#print axioms AncientKRF.Paper.theorem_2_15_le_four
#check AncientKRF.Paper.corollary_2_16_noncompact_le_four
#print axioms AncientKRF.Paper.corollary_2_16_noncompact_le_four
#check AncientKRF.Paper.FlowSplit.equation_2_3
#print axioms AncientKRF.Paper.FlowSplit.equation_2_3
#check AncientKRF.Paper.RicciShrinker.ancient_typeI
#print axioms AncientKRF.Paper.RicciShrinker.ancient_typeI
#check AncientKRF.Paper.FlowSplit.splits
#print axioms AncientKRF.Paper.FlowSplit.splits
#check AncientKRF.Paper.CompactShrink.Obstruction.ancient
#print axioms AncientKRF.Paper.CompactShrink.Obstruction.ancient
#check AncientKRF.Paper.lemma_2_3_flow_alternative
#print axioms AncientKRF.Paper.lemma_2_3_flow_alternative
#check AncientKRF.Paper.lemma_2_9_ii_flow_alternative
#print axioms AncientKRF.Paper.lemma_2_9_ii_flow_alternative
#check AncientKRF.Paper.Isotropic.ComplexStructure.Compatible.unique
#print axioms AncientKRF.Paper.Isotropic.ComplexStructure.Compatible.unique
#check AncientKRF.Paper.Isotropic.ComplexStructure.Paired.graph
#print axioms AncientKRF.Paper.Isotropic.ComplexStructure.Paired.graph
#check AncientKRF.Paper.Isotropic.Deform.Balanced.injective
#print axioms AncientKRF.Paper.Isotropic.Deform.Balanced.injective
#check AncientKRF.Paper.Isotropic.Deform.ParallelEnd.orthogonal
#print axioms AncientKRF.Paper.Isotropic.Deform.ParallelEnd.orthogonal
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.kahler_of_twist
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.kahler_of_twist
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.kahler_of_null_four
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.kahler_of_null_four
#check AncientKRF.Paper.CompactShrink.Obstruction.five_le
#print axioms AncientKRF.Paper.CompactShrink.Obstruction.five_le
#check AncientKRF.Paper.CompactShrink.symmetric_le_four
#print axioms AncientKRF.Paper.CompactShrink.symmetric_le_four
#check AncientKRF.Paper.lemma_2_3_le_four
#print axioms AncientKRF.Paper.lemma_2_3_le_four
#check AncientKRF.Paper.lemma_2_3_noncompact_le_five
#print axioms AncientKRF.Paper.lemma_2_3_noncompact_le_five
#check AncientKRF.Paper.lemma_2_9_ii_le_four
#print axioms AncientKRF.Paper.lemma_2_9_ii_le_four
#check AncientKRF.Paper.Isotropic.ComplexStructure.Action.not_five
#print axioms AncientKRF.Paper.Isotropic.ComplexStructure.Action.not_five
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Agree.commutator
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Agree.commutator
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.tangent_row
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.tangent_row
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.strict_of_positive_five
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.strict_of_positive_five
#check AncientKRF.Paper.CompactShrink.Obstruction.six_le
#print axioms AncientKRF.Paper.CompactShrink.Obstruction.six_le
#check AncientKRF.Paper.CompactShrink.symmetric_le_five
#print axioms AncientKRF.Paper.CompactShrink.symmetric_le_five
#check AncientKRF.Paper.lemma_2_3_le_five
#print axioms AncientKRF.Paper.lemma_2_3_le_five
#check AncientKRF.Paper.lemma_2_3_noncompact_le_six
#print axioms AncientKRF.Paper.lemma_2_3_noncompact_le_six
#check AncientKRF.Paper.lemma_2_9_ii_le_five
#print axioms AncientKRF.Paper.lemma_2_9_ii_le_five
#check AncientKRF.Paper.Isotropic.Deform.strict_forward
#print axioms AncientKRF.Paper.Isotropic.Deform.strict_forward
#check AncientKRF.Paper.RealLeaf.Obstruction.strict_five
#print axioms AncientKRF.Paper.RealLeaf.Obstruction.strict_five
#check AncientKRF.Paper.RealLeaf.Obstruction.four_alternative
#print axioms AncientKRF.Paper.RealLeaf.Obstruction.four_alternative
#check AncientKRF.Paper.Simons.Curvature.ric_anti
#print axioms AncientKRF.Paper.Simons.Curvature.ric_anti
#check AncientKRF.Paper.Simons.Curvature.jordan
#print axioms AncientKRF.Paper.Simons.Curvature.jordan
#check AncientKRF.Paper.Simons.System.proper_projection
#print axioms AncientKRF.Paper.Simons.System.proper_projection
#check AncientKRF.Paper.Simons.MinimalProjection.no_three
#print axioms AncientKRF.Paper.Simons.MinimalProjection.no_three
#check AncientKRF.Paper.Simons.MinimalProjection.small_range
#print axioms AncientKRF.Paper.Simons.MinimalProjection.small_range
#check AncientKRF.Paper.Simons.Transitive.turn_all
#print axioms AncientKRF.Paper.Simons.Transitive.turn_all
#check AncientKRF.Paper.Simons.Extension.commutes
#print axioms AncientKRF.Paper.Simons.Extension.commutes
#check AncientKRF.Paper.Simons.Curvature.ricci_alternative
#print axioms AncientKRF.Paper.Simons.Curvature.ricci_alternative
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Rows.Jet.agree
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Rows.Jet.agree
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Rows.act_mem
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Rows.act_mem
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Rows.generator
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Rows.generator
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Rows.proper
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Rows.proper
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Rows.alternative
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Rows.alternative
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Rows.einstein_or_kahler
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Rows.einstein_or_kahler
#check AncientKRF.Paper.CompactShrink.Obstruction.einstein
#print axioms AncientKRF.Paper.CompactShrink.Obstruction.einstein
#check AncientKRF.Paper.CompactShrink.Obstruction.potential
#print axioms AncientKRF.Paper.CompactShrink.Obstruction.potential
#check AncientKRF.Paper.RealLeaf.Obstruction.early_alternative
#print axioms AncientKRF.Paper.RealLeaf.Obstruction.early_alternative
#check AncientKRF.Paper.ConstantLine.constant
#print axioms AncientKRF.Paper.ConstantLine.constant
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.FixedTwist.time_invariant
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.FixedTwist.time_invariant
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.FixedTwist.agree
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.FixedTwist.agree
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.FixedTwist.common
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.FixedTwist.common
#check AncientKRF.Paper.RealLeaf.Obstruction.no_early_complex
#print axioms AncientKRF.Paper.RealLeaf.Obstruction.no_early_complex
#check AncientKRF.Paper.RealLeaf.Obstruction.no_kahler_tail
#print axioms AncientKRF.Paper.RealLeaf.Obstruction.no_kahler_tail
#check AncientKRF.Paper.RealLeaf.Obstruction.early_einstein
#print axioms AncientKRF.Paper.RealLeaf.Obstruction.early_einstein
#check AncientKRF.Paper.RealLeaf.Obstruction.shrink_of_null
#print axioms AncientKRF.Paper.RealLeaf.Obstruction.shrink_of_null
#check AncientKRF.Paper.RealLeaf.Obstruction.strict_le_five
#print axioms AncientKRF.Paper.RealLeaf.Obstruction.strict_le_five
#check AncientKRF.Paper.RealLeaf.Obstruction.alternative
#print axioms AncientKRF.Paper.RealLeaf.Obstruction.alternative
#check AncientKRF.Paper.Simons.Reaction.curvature
#print axioms AncientKRF.Paper.Simons.Reaction.curvature
#check AncientKRF.Paper.Simons.Reaction.cross
#print axioms AncientKRF.Paper.Simons.Reaction.cross
#check AncientKRF.Paper.Simons.Reaction.lowered
#print axioms AncientKRF.Paper.Simons.Reaction.lowered
#check AncientKRF.Paper.Simons.Reaction.contact
#print axioms AncientKRF.Paper.Simons.Reaction.contact
#check AncientKRF.Paper.Simons.Reaction.total_Q
#print axioms AncientKRF.Paper.Simons.Reaction.total_Q
#check AncientKRF.Paper.Simons.Reaction.score_Q
#print axioms AncientKRF.Paper.Simons.Reaction.score_Q
#check AncientKRF.Paper.Simons.Reaction.inward
#print axioms AncientKRF.Paper.Simons.Reaction.inward
#check AncientKRF.Paper.Simons.Reaction.trajectory
#print axioms AncientKRF.Paper.Simons.Reaction.trajectory
#check AncientKRF.Paper.Simons.Reaction.preserves
#print axioms AncientKRF.Paper.Simons.Reaction.preserves
#check AncientKRF.Paper.Simons.Reaction.tangent
#print axioms AncientKRF.Paper.Simons.Reaction.tangent
#check AncientKRF.Paper.Simons.mixed_trace
#print axioms AncientKRF.Paper.Simons.mixed_trace
#check AncientKRF.Paper.Simons.metric_generator
#print axioms AncientKRF.Paper.Simons.metric_generator
#check AncientKRF.Paper.Simons.twoEval_sq
#print axioms AncientKRF.Paper.Simons.twoEval_sq
#check AncientKRF.Paper.Simons.dominates_twoWeight
#print axioms AncientKRF.Paper.Simons.dominates_twoWeight
#check AncientKRF.Paper.Simons.dominates_score
#print axioms AncientKRF.Paper.Simons.dominates_score
#check AncientKRF.Paper.DualSlice.UnitPoint.compact
#print axioms AncientKRF.Paper.DualSlice.UnitPoint.compact
#check AncientKRF.Paper.DualSlice.UnitPoint.test
#print axioms AncientKRF.Paper.DualSlice.UnitPoint.test
#check AncientKRF.Paper.DualSlice.UnitPoint.estimate
#print axioms AncientKRF.Paper.DualSlice.UnitPoint.estimate
#check AncientKRF.Paper.DualSlice.UnitPoint.horizontal
#print axioms AncientKRF.Paper.DualSlice.UnitPoint.horizontal
#check AncientKRF.Paper.DualSlice.penalty_variation
#print axioms AncientKRF.Paper.DualSlice.penalty_variation
#check AncientKRF.Paper.Simons.Reaction.field_inward
#print axioms AncientKRF.Paper.Simons.Reaction.field_inward
#check AncientKRF.Paper.Simons.Reaction.unitPoint
#print axioms AncientKRF.Paper.Simons.Reaction.unitPoint
#check AncientKRF.Paper.Simons.Reaction.flat
#print axioms AncientKRF.Paper.Simons.Reaction.flat
#check AncientKRF.Paper.Simons.Reaction.compare
#print axioms AncientKRF.Paper.Simons.Reaction.compare
#check AncientKRF.Paper.Simons.Reaction.rigid
#print axioms AncientKRF.Paper.Simons.Reaction.rigid
#check AncientKRF.Paper.Einstein.fixed_point
#print axioms AncientKRF.Paper.Einstein.fixed_point
#check AncientKRF.Paper.CurvatureTrace.fixes_of_parallel
#print axioms AncientKRF.Paper.CurvatureTrace.fixes_of_parallel
#check AncientKRF.Paper.Simons.Reaction.fixed_support
#print axioms AncientKRF.Paper.Simons.Reaction.fixed_support
#check AncientKRF.Paper.Simons.Reaction.symmetric_unit
#print axioms AncientKRF.Paper.Simons.Reaction.symmetric_unit
#check AncientKRF.Paper.Simons.Reaction.coefficients
#print axioms AncientKRF.Paper.Simons.Reaction.coefficients
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.exists_coherent
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.exists_coherent
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Coherent.parallel
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Coherent.parallel
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Coherent.fixed
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Coherent.fixed
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Coherent.invariant
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Coherent.invariant
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.static_eq
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.static_eq
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.IsFrame.ricci
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.IsFrame.ricci
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.IsFrame.equation
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.IsFrame.equation
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.IsFrame.representative
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.IsFrame.representative
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.system
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.system
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.order_unit
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.order_unit
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.compact
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.compact
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.Fits.curvature
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.Fits.curvature
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.inward
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.inward
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.compact_family
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.compact_family
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.strict_of_transport
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.strict_of_transport
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.Matches.near
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.Matches.near
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.Represents.trace
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.Represents.trace
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.at_minimum
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.at_minimum
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.Fits.estimate
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.Fits.estimate
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.contact
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.contact
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.IsNormal.curve
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.IsNormal.curve
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.ContactProperty.carries
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.ContactProperty.carries
#check AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.parallel_of_transport
#print axioms AncientKRF.Paper.Isotropic.Deform.Jacobi.Comparison.Reference.parallel_of_transport
#check AncientKRF.Paper.parallel_of_einstein_pic
#print axioms AncientKRF.Paper.parallel_of_einstein_pic
#check AncientKRF.Paper.CompactShrink.no_obstruction
#print axioms AncientKRF.Paper.CompactShrink.no_obstruction
#check AncientKRF.Paper.CompactShrink.symmetric
#print axioms AncientKRF.Paper.CompactShrink.symmetric
#check AncientKRF.Paper.lemma_2_3
#print axioms AncientKRF.Paper.lemma_2_3
#check AncientKRF.Paper.lemma_2_3_noncompact
#print axioms AncientKRF.Paper.lemma_2_3_noncompact
#check AncientKRF.Paper.lemma_2_9_ii
#print axioms AncientKRF.Paper.lemma_2_9_ii
#check AncientKRF.Paper.RealLeaf.Obstruction.strict
#print axioms AncientKRF.Paper.RealLeaf.Obstruction.strict
#check AncientKRF.Paper.global_blowdown
#print axioms AncientKRF.Paper.global_blowdown
#check AncientKRF.Paper.symmetric_blowdown
#print axioms AncientKRF.Paper.symmetric_blowdown
#check AncientKRF.Paper.near_einstein_past
#print axioms AncientKRF.Paper.near_einstein_past
#check AncientKRF.Paper.approximated_blowdown
#print axioms AncientKRF.Paper.approximated_blowdown
#check AncientKRF.Paper.nonstrict_blowdown
#print axioms AncientKRF.Paper.nonstrict_blowdown
#check AncientKRF.Paper.RealLeaf.Obstruction.boundary
#print axioms AncientKRF.Paper.RealLeaf.Obstruction.boundary
#check AncientKRF.Paper.RealKappa.static_reduction
#print axioms AncientKRF.Paper.RealKappa.static_reduction
#check AncientKRF.Paper.Forward.maximal
#print axioms AncientKRF.Paper.Forward.maximal
#check AncientKRF.Paper.Forward.pinching
#print axioms AncientKRF.Paper.Forward.pinching
#check AncientKRF.Paper.Forward.volume_rescaled
#print axioms AncientKRF.Paper.Forward.volume_rescaled
#check AncientKRF.Paper.Forward.Samples.extract
#print axioms AncientKRF.Paper.Forward.Samples.extract
#check AncientKRF.Paper.DistanceCharts.diffeomorph
#print axioms AncientKRF.Paper.DistanceCharts.diffeomorph
#check AncientKRF.Paper.DistanceCharts.metric
#print axioms AncientKRF.Paper.DistanceCharts.metric
#check AncientKRF.Paper.Forward.restart
#print axioms AncientKRF.Paper.Forward.restart
#check AncientKRF.Paper.Forward.blowup
#print axioms AncientKRF.Paper.Forward.blowup
#check AncientKRF.Paper.Isotropic.Pinching.Profile.Criteria.endpoint
#print axioms AncientKRF.Paper.Isotropic.Pinching.Profile.Criteria.endpoint
#check AncientKRF.Paper.Forward.limiting_pinching
#print axioms AncientKRF.Paper.Forward.limiting_pinching
#check AncientKRF.Paper.Forward.high_ricci
#print axioms AncientKRF.Paper.Forward.high_ricci
#check AncientKRF.Paper.Forward.record_samples
#print axioms AncientKRF.Paper.Forward.record_samples
#check AncientKRF.Paper.Forward.Extract.constant_sectional
#print axioms AncientKRF.Paper.Forward.Extract.constant_sectional
#check AncientKRF.Paper.Forward.sphere
#print axioms AncientKRF.Paper.Forward.sphere
#check AncientKRF.Paper.RealLeaf.Obstruction.spherical_boundary
#print axioms AncientKRF.Paper.RealLeaf.Obstruction.spherical_boundary
#check AncientKRF.Paper.RealKappa.spherical_reduction
#print axioms AncientKRF.Paper.RealKappa.spherical_reduction
#check AncientKRF.Paper.Smith.second
#print axioms AncientKRF.Paper.Smith.second
#check AncientKRF.Paper.Smith.unique_other
#print axioms AncientKRF.Paper.Smith.unique_other
#check AncientKRF.Paper.Smith.Doubling.bounded_return
#print axioms AncientKRF.Paper.Smith.Doubling.bounded_return
#check AncientKRF.Paper.RoundSphere.pole
#print axioms AncientKRF.Paper.RoundSphere.pole
#check AncientKRF.Paper.RoundSphere.even_period
#print axioms AncientKRF.Paper.RoundSphere.even_period
#check AncientKRF.Paper.RoundSphere.nearby_hit
#print axioms AncientKRF.Paper.RoundSphere.nearby_hit
#check AncientKRF.Paper.RoundSphere.focus
#print axioms AncientKRF.Paper.RoundSphere.focus
#check AncientKRF.Paper.Smith.frequency
#print axioms AncientKRF.Paper.Smith.frequency
#check AncientKRF.Paper.RoundSphere.frequency_bound
#print axioms AncientKRF.Paper.RoundSphere.frequency_bound
#check AncientKRF.Paper.RoundSphere.radial_formula
#print axioms AncientKRF.Paper.RoundSphere.radial_formula
#check AncientKRF.Paper.CurvatureTrace.space_form_of_meridian
#print axioms AncientKRF.Paper.CurvatureTrace.space_form_of_meridian
#check AncientKRF.Paper.RealFactor.sphere_curvature
#print axioms AncientKRF.Paper.RealFactor.sphere_curvature
#check AncientKRF.Paper.RealFactor.sphere_strict
#print axioms AncientKRF.Paper.RealFactor.sphere_strict
#check AncientKRF.Paper.RealLeaf.Obstruction.impossible
#print axioms AncientKRF.Paper.RealLeaf.Obstruction.impossible
#check AncientKRF.Paper.RealKappa.classification
#print axioms AncientKRF.Paper.RealKappa.classification
#check AncientKRF.Paper.theorem_2_10
#print axioms AncientKRF.Paper.theorem_2_10
#check AncientKRF.Paper.theorem_2_15
#print axioms AncientKRF.Paper.theorem_2_15
#check AncientKRF.Paper.theorem_1_2
#print axioms AncientKRF.Paper.theorem_1_2
#check AncientKRF.Paper.corollary_2_16
#print axioms AncientKRF.Paper.corollary_2_16
#check AncientKRF.lemma_3_2
#print axioms AncientKRF.lemma_3_2
#check AncientKRF.theorem_3_3
#print axioms AncientKRF.theorem_3_3
#check AncientKRF.Paper.Potential.product
#print axioms AncientKRF.Paper.Potential.product
#check AncientKRF.Paper.Potential.descend
#print axioms AncientKRF.Paper.Potential.descend
#check AncientKRF.Paper.RealFlowCover.soliton
#print axioms AncientKRF.Paper.RealFlowCover.soliton
#check AncientKRF.Paper.RealFlowCover.shrinking
#print axioms AncientKRF.Paper.RealFlowCover.shrinking
#check AncientKRF.Paper.RealPresentation.shrinking
#print axioms AncientKRF.Paper.RealPresentation.shrinking
#check AncientKRF.Paper.RealPresentation.horizontal_iff
#print axioms AncientKRF.Paper.RealPresentation.horizontal_iff
#check AncientKRF.Paper.RealPresentation.vertical_iff
#print axioms AncientKRF.Paper.RealPresentation.vertical_iff
#check AncientKRF.Paper.RealPresentation.orthogonal
#print axioms AncientKRF.Paper.RealPresentation.orthogonal
#check AncientKRF.Paper.RealPresentation.tangent_split
#print axioms AncientKRF.Paper.RealPresentation.tangent_split
#check AncientKRF.AncientFlow
#print axioms AncientKRF.AncientFlow
#check AncientKRF.AncientFlow.IsTypeI
#print axioms AncientKRF.AncientFlow.IsTypeI
#check AncientKRF.AncientFlow.Noncollapsed
#print axioms AncientKRF.AncientFlow.Noncollapsed
#check AncientKRF.AncientFlow.UniformCurvature
#print axioms AncientKRF.AncientFlow.UniformCurvature
#check AncientKRF.AncientFlow.Kahler
#print axioms AncientKRF.AncientFlow.Kahler
#check AncientKRF.AncientFlow.HasBK
#print axioms AncientKRF.AncientFlow.HasBK
#check AncientKRF.AncientFlow.KappaSolution
#print axioms AncientKRF.AncientFlow.KappaSolution
#check AncientKRF.AncientFlow.curvature
#print axioms AncientKRF.AncientFlow.curvature
#check AncientKRF.Paper.PIC2
#print axioms AncientKRF.Paper.PIC2
#check AncientKRF.Paper.WeakPIC2
#print axioms AncientKRF.Paper.WeakPIC2
#check AncientKRF.Paper.RealKappa
#print axioms AncientKRF.Paper.RealKappa
#check AncientKRF.Paper.RicciShrinker
#print axioms AncientKRF.Paper.RicciShrinker
#check AncientKRF.Paper.RealPresentation
#print axioms AncientKRF.Paper.RealPresentation
#check AncientKRF.Paper.RealFlowCover
#print axioms AncientKRF.Paper.RealFlowCover
#check AncientKRF.Paper.SymmetricCover
#print axioms AncientKRF.Paper.SymmetricCover
#check AncientKRF.Paper.RealFactor
#print axioms AncientKRF.Paper.RealFactor
#check AncientKRF.Paper.Centered
#print axioms AncientKRF.Paper.Centered
#check AncientKRF.Paper.WeakPIC1
#print axioms AncientKRF.Paper.WeakPIC1
#check AncientKRF.Paper.OrthogonalBK
#print axioms AncientKRF.Paper.OrthogonalBK
#check AncientKRF.Paper.KahlerPresentation
#print axioms AncientKRF.Paper.KahlerPresentation
#check AncientKRF.Paper.ParabolicChart
#print axioms AncientKRF.Paper.ParabolicChart
#check AncientKRF.Paper.MixedMetricBound
#print axioms AncientKRF.Paper.MixedMetricBound
#check AncientKRF.Paper.MixedMetricBound.actual
#print axioms AncientKRF.Paper.MixedMetricBound.actual
#check AncientKRF.Paper.pointed_mixed_bounds
#print axioms AncientKRF.Paper.pointed_mixed_bounds
#check AncientKRF.Paper.WindowExtraction.mixed_time
#print axioms AncientKRF.Paper.WindowExtraction.mixed_time
#check AncientKRF.Paper.ParabolicChart.mixed_error
#print axioms AncientKRF.Paper.ParabolicChart.mixed_error
#check AncientKRF.Paper.ParabolicChart.mixed_derivatives
#print axioms AncientKRF.Paper.ParabolicChart.mixed_derivatives
#check AncientKRF.Product.Models
#print axioms AncientKRF.Product.Models
#check AncientKRF.CompactHermitianSymmetric
#print axioms AncientKRF.CompactHermitianSymmetric
#check AncientKRF.Paper.RealPresentation.fundamental_at
#print axioms AncientKRF.Paper.RealPresentation.fundamental_at
#check AncientKRF.Paper.RicciShrinker.ancient_typeI_of_bounded
#print axioms AncientKRF.Paper.RicciShrinker.ancient_typeI_of_bounded
#check AncientKRF.Paper.RicciShrinker.ancient_slice
#print axioms AncientKRF.Paper.RicciShrinker.ancient_slice
#check AncientKRF.Paper.RicciShrinker.ancient
#print axioms AncientKRF.Paper.RicciShrinker.ancient
#check AncientKRF.Paper.homogeneous_growth
#print axioms AncientKRF.Paper.homogeneous_growth
#check AncientKRF.Paper.AffineEvolution.profile
#print axioms AncientKRF.Paper.AffineEvolution.profile
#check AncientKRF.Paper.AffineEvolution.terminal_rate
#print axioms AncientKRF.Paper.AffineEvolution.terminal_rate
#check AncientKRF.Paper.KahlerPresentation.scalar_rate_one
#print axioms AncientKRF.Paper.KahlerPresentation.scalar_rate_one
#check AncientKRF.Paper.InKahlerModels.terminal_rate
#print axioms AncientKRF.Paper.InKahlerModels.terminal_rate
#check AncientKRF.Paper.KahlerData.simply_connected
#print axioms AncientKRF.Paper.KahlerData.simply_connected
#check AncientKRF.Paper.KahlerData.trivial_deck
#print axioms AncientKRF.Paper.KahlerData.trivial_deck
#check AncientKRF.AncientFlow.KappaSolution.theorem_3_3_product
#print axioms AncientKRF.AncientFlow.KappaSolution.theorem_3_3_product
#check AncientKRF.SliceNoncollapsed
#print axioms AncientKRF.SliceNoncollapsed
#check AncientKRF.Paper.KahlerData
#print axioms AncientKRF.Paper.KahlerData
#check AncientKRF.Paper.PointedComparison.errorSq
#print axioms AncientKRF.Paper.PointedComparison.errorSq
#check AncientKRF.Paper.PointedComparison.complexSq
#print axioms AncientKRF.Paper.PointedComparison.complexSq
#check AncientKRF.Paper.ModelChart
#print axioms AncientKRF.Paper.ModelChart
#check AncientKRF.Paper.OverlapMatching
#print axioms AncientKRF.Paper.OverlapMatching
#check AncientKRF.Paper.MarkedChart.Matching
#print axioms AncientKRF.Paper.MarkedChart.Matching
#check AncientKRF.Paper.MarkedChart.HolomorphicMatch
#print axioms AncientKRF.Paper.MarkedChart.HolomorphicMatch
#check AncientKRF.Paper.MarkedChart.NearMatch
#print axioms AncientKRF.Paper.MarkedChart.NearMatch
#check AncientKRF.Paper.MarkedChart.NearMatch.Conclusion
#print axioms AncientKRF.Paper.MarkedChart.NearMatch.Conclusion
#check AncientKRF.Paper.HighModels
#print axioms AncientKRF.Paper.HighModels
#check AncientKRF.Paper.WeakPIC
#print axioms AncientKRF.Paper.WeakPIC

#check AncientKRF.Paper.lemma_2_6_smooth
#print axioms AncientKRF.Paper.lemma_2_6_smooth
#check AncientKRF.Paper.RealFactor.isometry_of_eq_dim
#print axioms AncientKRF.Paper.RealFactor.isometry_of_eq_dim
#check AncientKRF.Paper.lemma_2_13_smooth
#print axioms AncientKRF.Paper.lemma_2_13_smooth
#check AncientKRF.Paper.DistanceCharts.diffeomorph_complete
#print axioms AncientKRF.Paper.DistanceCharts.diffeomorph_complete
#check AncientKRF.Paper.DistanceCharts.metric_complete
#print axioms AncientKRF.Paper.DistanceCharts.metric_complete
#check AncientKRF.Paper.Conjugacy.Motion.minimizing_on_compact
#print axioms AncientKRF.Paper.Conjugacy.Motion.minimizing_on_compact
#check AncientKRF.Paper.common_order_bound
#print axioms AncientKRF.Paper.common_order_bound
#check AncientKRF.Paper.lemma_2_7_uniform
#print axioms AncientKRF.Paper.lemma_2_7_uniform
#check AncientKRF.Paper.remark_2_8_intrinsic
#print axioms AncientKRF.Paper.remark_2_8_intrinsic
#check AncientKRF.Paper.lemma_2_9_ii_mixed
#print axioms AncientKRF.Paper.lemma_2_9_ii_mixed
#check AncientKRF.Paper.mixed_blowdown
#print axioms AncientKRF.Paper.mixed_blowdown
#check AncientKRF.Paper.blowdownFlow
#print axioms AncientKRF.Paper.blowdownFlow
#check AncientKRF.Paper.blowdownFlow_solves
#print axioms AncientKRF.Paper.blowdownFlow_solves
#check AncientKRF.Paper.blowdownSeq
#print axioms AncientKRF.Paper.blowdownSeq
#check AncientKRF.Paper.blowdownMaps
#print axioms AncientKRF.Paper.blowdownMaps
#check AncientKRF.Paper.blowdown_spatial
#print axioms AncientKRF.Paper.blowdown_spatial
#check AncientKRF.Paper.vanishing_tolerance
#print axioms AncientKRF.Paper.vanishing_tolerance
#check AncientKRF.Paper.lemmas_3_10_3_11
#print axioms AncientKRF.Paper.lemmas_3_10_3_11
#check AncientKRF.Paper.lemma_3_14_connected
#print axioms AncientKRF.Paper.lemma_3_14_connected
#check AncientKRF.Paper.open_kahler
#print axioms AncientKRF.Paper.open_kahler
#check AncientKRF.Paper.open_bk
#print axioms AncientKRF.Paper.open_bk
#check AncientKRF.Paper.restrictComplex
#print axioms AncientKRF.Paper.restrictComplex
#check AncientKRF.Paper.complexFrameSq_bound
#print axioms AncientKRF.Paper.complexFrameSq_bound
#check AncientKRF.Paper.ParabolicChart.complex_frame
#print axioms AncientKRF.Paper.ParabolicChart.complex_frame
#check AncientKRF.Paper.ParabolicChart.complex_hs
#print axioms AncientKRF.Paper.ParabolicChart.complex_hs
#check AncientKRF.Paper.MixedBlowdown
#print axioms AncientKRF.Paper.MixedBlowdown
#check AncientKRF.Paper.MatchedLeaves
#print axioms AncientKRF.Paper.MatchedLeaves
#check AncientKRF.Paper.complexFrameSq
#print axioms AncientKRF.Paper.complexFrameSq
#check AncientKRF.RealBackward.CompleteLimit
#print axioms AncientKRF.RealBackward.CompleteLimit
#check AncientKRF.RealBackward.SmoothOnCompacts
#print axioms AncientKRF.RealBackward.SmoothOnCompacts
#check AncientKRF.Paper.GlobalSymmetry
#print axioms AncientKRF.Paper.GlobalSymmetry
#check AncientKRF.Paper.Factorwise
#print axioms AncientKRF.Paper.Factorwise
#check AncientKRF.Paper.Factorwise.Pullbacks
#print axioms AncientKRF.Paper.Factorwise.Pullbacks
#check AncientKRF.Paper.PointedModel
#print axioms AncientKRF.Paper.PointedModel
#check AncientKRF.Paper.PointedModel.Convergence
#print axioms AncientKRF.Paper.PointedModel.Convergence
#check AncientKRF.Paper.PointedFactor.Convergence
#print axioms AncientKRF.Paper.PointedFactor.Convergence
#check AncientKRF.Paper.MarkedChart
#print axioms AncientKRF.Paper.MarkedChart
#check AncientKRF.Paper.MarkedChart.W
#print axioms AncientKRF.Paper.MarkedChart.W
#check AncientKRF.Paper.MarkedChart.V
#print axioms AncientKRF.Paper.MarkedChart.V
#check AncientKRF.Paper.LeafProduct.Homologous
#print axioms AncientKRF.Paper.LeafProduct.Homologous
#check AncientKRF.Paper.FormPower.period
#print axioms AncientKRF.Paper.FormPower.period
#check AncientKRF.paperRm
#print axioms AncientKRF.paperRm
#check AncientKRF.ComplexBK
#print axioms AncientKRF.ComplexBK
#check AncientKRF.IsKahler
#print axioms AncientKRF.IsKahler
#check AncientKRF.BKAt
#print axioms AncientKRF.BKAt

#check AncientKRF.Paper.open_noncollapsed
#print axioms AncientKRF.Paper.open_noncollapsed
#check AncientKRF.Paper.open_shrinker
#print axioms AncientKRF.Paper.open_shrinker
#check AncientKRF.Paper.component_loops
#print axioms AncientKRF.Paper.component_loops
#check AncientKRF.Paper.lemma_2_4_at
#print axioms AncientKRF.Paper.lemma_2_4_at
#check AncientKRF.Paper.open_solution
#print axioms AncientKRF.Paper.open_solution
#check AncientKRF.Paper.local_minimum
#print axioms AncientKRF.Paper.local_minimum
#check AncientKRF.Paper.lemma_3_2_all
#print axioms AncientKRF.Paper.lemma_3_2_all
#check AncientKRF.Paper.lemma_3_6_marked
#print axioms AncientKRF.Paper.lemma_3_6_marked
#check AncientKRF.Paper.lemmas_3_8_3_9
#print axioms AncientKRF.Paper.lemmas_3_8_3_9
#check AncientKRF.Paper.MarkedFactors.max_lower
#print axioms AncientKRF.Paper.MarkedFactors.max_lower
#check AncientKRF.Paper.tubeThreshold_pos
#print axioms AncientKRF.Paper.tubeThreshold_pos
#check AncientKRF.Paper.HermitianFactor
#print axioms AncientKRF.Paper.HermitianFactor
#check AncientKRF.Paper.AffineEvolution
#print axioms AncientKRF.Paper.AffineEvolution
#check AncientKRF.Paper.LeafProduct.Einstein
#print axioms AncientKRF.Paper.LeafProduct.Einstein
#check AncientKRF.Paper.LeafProduct.modelVolume
#print axioms AncientKRF.Paper.LeafProduct.modelVolume
#check AncientKRF.Paper.MarkedFactors.V
#print axioms AncientKRF.Paper.MarkedFactors.V
#check AncientKRF.Paper.MarkedChart.SamePeriod
#print axioms AncientKRF.Paper.MarkedChart.SamePeriod
#check AncientKRF.Paper.chartCost
#print axioms AncientKRF.Paper.chartCost
#check AncientKRF.Paper.leafThreshold
#print axioms AncientKRF.Paper.leafThreshold
#check AncientKRF.Paper.tubeThreshold
#print axioms AncientKRF.Paper.tubeThreshold
#check AncientKRF.Paper.commonBound
#print axioms AncientKRF.Paper.commonBound
#check AncientKRF.Paper.BilinearOrthogonal
#print axioms AncientKRF.Paper.BilinearOrthogonal
#check AncientKRF.IsHol
#print axioms AncientKRF.IsHol
#check AncientKRF.JointSmooth
#print axioms AncientKRF.JointSmooth

#check AncientKRF.Paper.RealModel
#print axioms AncientKRF.Paper.RealModel
#check AncientKRF.Paper.RealPresentation.FundamentalChart
#print axioms AncientKRF.Paper.RealPresentation.FundamentalChart
#check AncientKRF.Paper.ChartLift
#print axioms AncientKRF.Paper.ChartLift
#check AncientKRF.Paper.Factorwise.SmoothProduct
#print axioms AncientKRF.Paper.Factorwise.SmoothProduct
#check AncientKRF.Paper.MarkedFactors
#print axioms AncientKRF.Paper.MarkedFactors
#check AncientKRF.Paper.ProductMarking
#print axioms AncientKRF.Paper.ProductMarking

/- Unfold the main structures and bundled hypotheses for the signature review. -/
#print AncientKRF.AncientFlow
#print AncientKRF.AncientFlow.IsTypeI
#print AncientKRF.AncientFlow.Noncollapsed
#print AncientKRF.AncientFlow.UniformCurvature
#print AncientKRF.AncientFlow.KappaSolution
#print AncientKRF.SliceNoncollapsed
#print AncientKRF.Paper.KahlerData
#print AncientKRF.Product.Models
#print AncientKRF.CompactHermitianSymmetric
#print AncientKRF.Paper.PIC2
#print AncientKRF.Paper.WeakPIC2
#print AncientKRF.Paper.WeakPIC1
#print AncientKRF.Paper.RealKappa
#print AncientKRF.Paper.RicciShrinker
#print AncientKRF.Paper.RealPresentation
#print AncientKRF.Paper.RealFactor
#print AncientKRF.Paper.SymmetricCover
#print AncientKRF.Paper.RealFlowCover
#print AncientKRF.Paper.InRealModuli
#print AncientKRF.Paper.RealModel
#print AncientKRF.Paper.RealPresentation.FundamentalChart
#print AncientKRF.Paper.ChartLift
#print AncientKRF.Paper.ModuliLimit
#print AncientKRF.Paper.PointedComparison
#print AncientKRF.Paper.PointedComparison.errorSq
#print AncientKRF.Paper.PointedComparison.complexSq
#print AncientKRF.Paper.RealClose
#print AncientKRF.Paper.KahlerClose
#print AncientKRF.Paper.InKahlerModels
#print AncientKRF.Paper.KahlerPresentation
#print AncientKRF.Paper.Factorwise.SmoothProduct
#print AncientKRF.Paper.MarkedFactors
#print AncientKRF.Paper.ProductMarking
#print AncientKRF.Paper.ModelChart
#print AncientKRF.Paper.OverlapMatching
#print AncientKRF.Paper.MarkedChart.Matching
#print AncientKRF.Paper.MarkedChart.HolomorphicMatch
#print AncientKRF.Paper.MarkedChart.NearMatch
#print AncientKRF.Paper.MarkedChart.NearMatch.Conclusion
#print AncientKRF.Paper.HighModels
#print AncientKRF.Paper.ParabolicChart
#print AncientKRF.Paper.MixedMetricBound
#print AncientKRF.Paper.OrthogonalBK
#print AncientKRF.Paper.WeakPIC
#print AncientKRF.Paper.MixedBlowdown
#print AncientKRF.Paper.MatchedLeaves
#print AncientKRF.Paper.complexFrameSq
#print AncientKRF.RealBackward.CompleteLimit
#print AncientKRF.RealBackward.SmoothOnCompacts
#print AncientKRF.Paper.SelfSimilarLimit
#print AncientKRF.Paper.GlobalSymmetry
#print AncientKRF.Paper.RealFactor.Isometric
#print AncientKRF.Paper.Factorwise
#print AncientKRF.Paper.Factorwise.Pullbacks
#print AncientKRF.Paper.PointedModel
#print AncientKRF.Paper.PointedModel.Convergence
#print AncientKRF.Paper.PointedFactor.Convergence
#print AncientKRF.Paper.MarkedChart
#print AncientKRF.Paper.MarkedChart.W
#print AncientKRF.Paper.MarkedChart.V
#print AncientKRF.Paper.LeafProduct.Homologous
#print AncientKRF.Paper.FormPower.period
#print AncientKRF.paperRm
#print AncientKRF.ComplexBK
#print AncientKRF.IsKahler
#print AncientKRF.BKAt
#print AncientKRF.AncientFlow.Kahler
#print AncientKRF.AncientFlow.HasBK
#print AncientKRF.Paper.HermitianFactor
#print AncientKRF.Paper.AffineEvolution
#print AncientKRF.Paper.LeafProduct.Einstein
#print AncientKRF.Paper.LeafProduct.modelVolume
#print AncientKRF.Paper.MarkedFactors.V
#print AncientKRF.Paper.MarkedChart.SamePeriod
#print AncientKRF.Paper.chartCost
#print AncientKRF.Paper.leafThreshold
#print AncientKRF.Paper.tubeThreshold
#print AncientKRF.Paper.commonBound
#print AncientKRF.Paper.BilinearOrthogonal
#print AncientKRF.Paper.CanonicalShrinking
#print AncientKRF.IsHol
#print AncientKRF.JointSmooth
