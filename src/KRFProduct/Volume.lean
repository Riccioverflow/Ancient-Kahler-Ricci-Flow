import KRFExperiment.Noncollapse
import DifferentialGeometry.Geometry.Metric.Product.SurfaceProductVolume
import DifferentialGeometry.Geometry.Metric.Product.ScalarCurvature

/-!
# Descent of Definition 2.1(ii) by a Euclidean line

The product-ball comparison and the scalar identity work in any dimension.
The cancellation below adapts the last step of SurfaceProductVolume.lean
(Apache-2.0, see DifferentialGeometry-LICENSE and DifferentialGeometry-NOTICE).
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF.Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {κ : ℝ}

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem prod_inner (h : SmoothRiemannianMetric I M)
    (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ,ℝ)) p) :
    (h.prod (euclideanMetric (E := ℝ))).inner p v w =
      h.inner p.1 v.1 w.1 + v.2 * w.2 := by
  rw [SmoothRiemannianMetric.prod_inner, mul_comm]
  rfl

variable [I.Boundaryless]

omit [SigmaCompactSpace M] in
theorem prod_scalar (h : SmoothRiemannianMetric I M) (p : M × ℝ) :
    metricScalarAt (h.prod (euclideanMetric (E := ℝ))) p = metricScalarAt h p.1 :=
  Metric.metricScalarAt_product_real_of_inner_eq h _
    (fun x s v w a b => prod_inner h (x,s) (v,a) (w,b)) p.1 p.2

theorem half_noncollapsed (h : SmoothRiemannianMetric I M)
    (nc : SliceNoncollapsed (h.prod (euclideanMetric (E := ℝ))) κ) :
    SliceNoncollapsed h (κ / 2) := by
  let g := h.prod (euclideanMetric (E := ℝ))
  refine ⟨half_pos nc.1, ?_⟩
  intro p r hr hs
  have scalar (q : M × ℝ) (hq : q ∈ riemannianBallOf g (p,0) r) :
      metricScalarAt g q ≤ 1 / r ^ 2 := by
    rw [prod_scalar]
    apply hs
    exact lt_of_le_of_lt (Metric.surfaceProduct_fst_edist_le h g (prod_inner h) (p,0) q) hq
  have bound := (nc.2 (p,0) r hr scalar).trans
    (Metric.volume_prod_ball_le h g (prod_inner h) p r hr)
  rw [Module.finrank_prod, Module.finrank_self] at bound
  have ht : 0 < 2 * r := mul_pos (by norm_num) hr
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ht).ne'
    ENNReal.ofReal_ne_top).mp
  refine le_trans (le_of_eq ?_) bound
  rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (half_pos nc.1).le,
    ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul nc.1.le]
  congr 1
  rw [pow_succ]
  ring

end AncientKRF.Product
