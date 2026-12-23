import KRFProduct
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.PeakFlow.line_alternative,
    ``AncientKRF.AncientFlow.KappaSolution.peak_line,
    ``AncientKRF.Product.combine_iso,
    ``AncientKRF.Product.combine_deriv,
    ``AncientKRF.Product.push_back,
    ``AncientKRF.Product.descend,
    ``AncientKRF.Product.vertical_const,
    ``AncientKRF.Product.fiber_pair,
    ``AncientKRF.Product.fiber_eq,
    ``AncientKRF.Product.slice_parallel,
    ``AncientKRF.Product.pairing_image,
    ``AncientKRF.Product.CommonUnit.image,
    ``AncientKRF.Product.parallel_image,
    ``AncientKRF.Product.unit_nontrivial,
    ``AncientKRF.Product.split_pair,
    ``AncientKRF.HasLine.plane,
    ``AncientKRF.PeakFlow.plane_alternative,
    ``AncientKRF.AncientFlow.KappaSolution.peak_plane,
    ``AncientKRF.Product.CommonUnit.slice,
    ``AncientKRF.Product.slice_apply,
    ``AncientKRF.Product.split_line,
    ``AncientKRF.SliceNoncollapsed.cross,
    ``AncientKRF.SliceNoncollapsed.factor,
    ``AncientKRF.PeakFlow.pair,
    ``AncientKRF.Product.prod_inner,
    ``AncientKRF.Product.prod_scalar,
    ``AncientKRF.Product.half_noncollapsed
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.AncientFlow.KappaSolution.peak_plane
#print axioms AncientKRF.AncientFlow.KappaSolution.peak_line
#print axioms AncientKRF.Product.split_pair
#print axioms AncientKRF.Product.split_line
#print axioms AncientKRF.Product.descend
#print axioms AncientKRF.Product.fiber_eq
#print axioms AncientKRF.SliceNoncollapsed.factor
#print axioms AncientKRF.Product.half_noncollapsed
#print axioms DifferentialGeometry.Geometry.Connection.exists_global_product_metric_family_from_common_parallel_unit_section
#print axioms DifferentialGeometry.Geometry.Metric.volume_prod_ball_le
#print axioms DifferentialGeometry.Geometry.Metric.metricScalarAt_product_real_of_inner_eq
#print axioms DifferentialGeometry.Geometry.Comparison.Volume.riemannianBallOf_volume_pullbackMetricCross
