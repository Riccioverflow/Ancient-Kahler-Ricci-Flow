import KRFFactor.Inherit
import KRFRadial.Metric
import KRFRank.ModelCurvature

/-! # Scalar pinching and parallel curvature on a product with two curved factors -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {l m : ℕ} {N X : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin l)) N]
  [IsManifold (𝓡 l) ∞ N] [T2Space N] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X] [T2Space X]
  {g : SmoothRiemannianMetric (𝓡 l) N} {k : SmoothRiemannianMetric (𝓡 m) X}
  {κ δ : ℝ}

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {a : ℝ}
local notation "Iₚ" => ModelWithCorners.prod (𝓡 l) (𝓡 m)

variable {A : TangentJ (𝓡 l) N} {B : TangentJ (𝓡 m) X}

theorem Factor.product_pinched [NeZero l] [NeZero m] (e : (N × X) ≃ₘ⟮Iₚ,𝓡 n⟯ M)
    (he : pullbackMetricCross G e = g.prod k)
    (hA : IsKahler g A) (hB : IsKahler k B)
    (hg : ∀ x, BKAt g A x) (hk : ∀ y, BKAt k B y)
    (hp : ∀ x v, a * metricScalarAt G x * G.inner x v v ≤ ricciTensor G x v v)
    (hr : ∀ x, 0 ≤ metricScalarAt G x) (hd : δ^2 ≤ a) (x : N) (y : X) :
    δ^2 * (metricScalarAt g x + metricScalarAt k y) ≤ min (metricScalarAt g x) (metricScalarAt k y) := by
  have hs := metricScalar_cross G e (x,y)
  rw [he,metricScalarAt_productMetric] at hs
  have hb (v : TangentSpace Iₚ (x,y)) :
      a * metricScalarAt G (e (x,y)) * (g.inner x v.1 v.1 + k.inner y v.2 v.2) ≤
        ricciTensor g x v.1 v.1 + ricciTensor k y v.2 v.2 := by
    have h := hp (e (x,y)) (mfderiv Iₚ (𝓡 n) e (x,y) v)
    rw [← ricciTensor_cross,← pullbackMetricCross_inner,he,
      SmoothRiemannianMetric.prod_inner,ricciTensor_productMetric] at h
    exact h
  rw [hs]
  refine (mul_le_mul_of_nonneg_right hd (hr _)).trans (le_min ?_ ?_)
  · obtain ⟨v,hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin l))
    have hh := hb (v,0)
    simp only [map_zero,add_zero] at hh
    exact (mul_le_mul_iff_left₀ (g.pos x v hv)).mp
      (hh.trans (Radial.ricci_diag hA x (hg x) v))
  obtain ⟨w,hw⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin m))
  have hh := hb (0,w)
  simp only [map_zero,zero_add] at hh
  exact (mul_le_mul_iff_left₀ (k.pos y w hw)).mp
    (hh.trans (Radial.ricci_diag hB y (hk y) w))

open Symmetry
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Operator

theorem Factor.parallel_product (e : (N × X) ≃ₘ⟮Iₚ,𝓡 n⟯ M)
    (he : pullbackMetricCross G e = g.prod k) (hg : ParallelCurvature g)
    (hk : ParallelCurvature k) : ParallelCurvature G := by
  rw [parallel_iff] at hg hk ⊢
  intro p
  obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective p
  refine (curvatureDerivativeNorm_pullbackMetricCross G e 1 (x,y)).symm.trans ?_
  rw [he,norm_iff]
  apply ContinuousMultilinearMap.ext
  intro w
  rw [curvCovDeriv_prod_apply,(norm_iff _ _).mp (hg x),(norm_iff _ _).mp (hk y)]
  simp

end AncientKRF
end
