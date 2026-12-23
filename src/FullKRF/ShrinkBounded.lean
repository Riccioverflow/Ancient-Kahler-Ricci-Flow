import FullKRF.ShrinkAncient
import KRFDilation.Compactness
import DifferentialGeometry.Geometry.Curvature.CrossModelCurvatureTransport

/-! # Bounded shrinkers give Type-I ancient flows without a sign condition -/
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
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
open DifferentialGeometry.RicciFlow.Soliton

theorem rmNorm_pullback (g : SmoothRiemannianMetric (𝓡 n) M)
    (e : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M) (x : M) : rmNorm (pullbackMetric g e) x = rmNorm g (e x) := by
  have he : pullbackMetric g e = pullbackMetricCross g e := by
    apply SmoothRiemannianMetric.ext_inner
    intro p v w
    rw [pullbackMetric_inner,pullbackMetricCross_inner]
  unfold rmNorm
  rw [he,metricRmNormSq_pullbackCross]

namespace RicciShrinker
variable [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]
    {f : C^∞⟮𝓡 n,M;ℝ⟯}

/-- The ancient flow is shifted so the metric of the soliton occurs at
time −1/2. The scale factor is 1/2 − t. -/
theorem ancient_typeI_of_bounded (h : RicciShrinker G f)
    (hb : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, rmNorm G x ≤ B) : h.ancient.IsTypeI := by
  obtain ⟨B,hB,hb⟩ := hb
  refine ⟨2*B+1,by positivity,?_⟩
  intro t ht x
  change rmNorm (canonicalMetricFamily G f 1 h.complete h.equation (1/2+t)) x ≤ _
  rw [canonicalMetricFamily_eq _ _ _ _ _ (shifted_domain ht),canonicalMetric,
    rmNorm_pullback,rmNorm_scale,inv_mul_eq_div]
  have h₀ : 0 < 1-1*(1/2+t) := by linarith
  apply le_trans (div_le_div_of_nonneg_right (hb _) h₀.le)
  rw [div_le_div_iff₀ h₀ (by positivity),abs_of_nonpos ht]
  nlinarith

end RicciShrinker

end Paper
end AncientKRF
end
