import KRFReduction
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Reduction.nonneg_at_right_max,
    ``AncientKRF.Reduction.inverse_bound,
    ``AncientKRF.Reduction.no_positive_future,
    ``AncientKRF.Reduction.scalar_min_derivative,
    ``AncientKRF.Reduction.not_compact_of_scalar,
    ``AncientKRF.Eternal.RealLimit.noncompact,
    ``AncientKRF.coverJ_intertwines,
    ``AncientKRF.IsKahler.cover_parallel,
    ``AncientKRF.IsKahler.universalCover,
    ``AncientKRF.BKAt.universalCover,
    ``AncientKRF.cover_rmNorm,
    ``AncientKRF.SliceNoncollapsed.universalCover,
    ``AncientKRF.EternalKappaSolution.solution,
    ``AncientKRF.EternalKappaSolution.noncompact,
    ``AncientKRF.EternalKappaSolution.universalCover,
    ``AncientKRF.ScalarPeak.universalCover,
    ``AncientKRF.EternalKappaSolution.peak_cover,
    ``AncientKRF.AncientFlow.KappaSolution.peak_cover
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.AncientFlow.KappaSolution.peak_cover
#print axioms AncientKRF.Reduction.not_compact_of_scalar
#print axioms AncientKRF.SliceNoncollapsed.universalCover
#print axioms AncientKRF.IsKahler.universalCover
#print axioms AncientKRF.EternalKappaSolution.universalCover
#print axioms AncientKRF.ScalarPeak.universalCover
#print axioms DifferentialGeometry.RicciFlow.scalar_curvature_positive_of_nonnegative_initial
#print axioms DifferentialGeometry.Geometry.Comparison.Volume.universalCover_volume_image_le_geometry
