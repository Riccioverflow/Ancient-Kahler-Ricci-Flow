import KRFFactor.Inherit
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceRicciAlgebra

/-! # Ricci pinching on the product compares both surface scalar curvatures to their sum -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF.Factor
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {N X : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold (𝓡 2) ∞ N] [T2Space N] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] [T2Space X]
  {g : SmoothRiemannianMetric (𝓡 2) N} {k : SmoothRiemannianMetric (𝓡 2) X}
  {κ δ : ℝ}

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {a : ℝ}

local notation "I₄" => ModelWithCorners.prod (𝓡 2) (𝓡 2)

theorem surface_pinched (e : (N × X) ≃ₘ⟮I₄,𝓡 n⟯ M)
    (he : pullbackMetricCross G e = g.prod k)
    (hp : ∀ x v, a * metricScalarAt G x * G.inner x v v ≤ ricciTensor G x v v)
    (hr : ∀ x, 0 ≤ metricScalarAt G x) (hd : δ^2 ≤ 2*a) (x : N) (y : X) :
    δ^2 * (metricScalarAt g x + metricScalarAt k y) ≤ min (metricScalarAt g x) (metricScalarAt k y) := by
  have hs := metricScalar_cross G e (x,y)
  rw [he,metricScalarAt_productMetric] at hs
  have hb (v : TangentSpace I₄ (x,y)) :
      a * metricScalarAt G (e (x,y)) * (g.inner x v.1 v.1 + k.inner y v.2 v.2) ≤
        (metricScalarAt g x / 2) * g.inner x v.1 v.1 +
        (metricScalarAt k y / 2) * k.inner y v.2 v.2 := by
    have h := hp (e (x,y)) (mfderiv I₄ (𝓡 n) e (x,y) v)
    rw [← ricciTensor_cross,← pullbackMetricCross_inner,he,
      SmoothRiemannianMetric.prod_inner,ricciTensor_productMetric,
      ricciTensor_apply_of_finrank_two g (by simp),ricciTensor_apply_of_finrank_two k (by simp)] at h
    exact h
  rw [hs]
  refine (mul_le_mul_of_nonneg_right hd (hr _)).trans (le_min ?_ ?_)
  · obtain ⟨v,hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
    have hh := hb (v,0)
    simp only [map_zero,mul_zero,add_zero] at hh
    linarith only [(mul_le_mul_iff_left₀ (g.pos x v hv)).mp hh]
  obtain ⟨w,hw⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  have hh := hb (0,w)
  simp only [map_zero,mul_zero,zero_add] at hh
  linarith only [(mul_le_mul_iff_left₀ (k.pos y w hw)).mp hh]

end AncientKRF.Factor
end
