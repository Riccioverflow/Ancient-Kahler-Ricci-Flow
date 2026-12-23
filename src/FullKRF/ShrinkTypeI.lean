import FullKRF.RealProductInherit
import FullKRF.ShrinkSlices

/-! # Type-I curvature control for the canonical ancient flow of a compact weak PIC₂ shrinker -/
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
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Soliton

namespace RicciShrinker
variable [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]
    {f : C^∞⟮𝓡 n,M;ℝ⟯}

theorem ancient_typeI_of_scalar (h : RicciShrinker G f)
    (hp : ∀ x, PIC2 (paperRm G x)) {D : ℝ} (hd : 0 < D)
    (hb : ∀ x, metricScalarAt G x ≤ D) : h.ancient.IsTypeI := by
  refine (h.ancient_pic hp).typeI_of_scalar (show 0 < 2*D by positivity) ?_
  intro t ht x
  change metricScalarAt (canonicalMetricFamily G f 1 h.complete h.equation (1/2+t)) x ≤ _
  rw [canonicalMetricFamily_eq _ _ _ _ _ (shifted_domain ht),canonicalMetric,
    metricScalarAt_pullback,scalar_scale,inv_mul_eq_div]
  have h₀ : 0 < 1-1*(1/2+t) := by linarith
  apply le_trans (div_le_div_of_nonneg_right (hb _) h₀.le)
  rw [div_le_div_iff₀ h₀ (by positivity),abs_of_nonpos ht]
  nlinarith

theorem ancient_typeI [CompactSpace M] (h : RicciShrinker G f)
    (hp : ∀ x, PIC2 (paperRm G x)) : h.ancient.IsTypeI := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.2.continuous.continuousOn
  apply h.ancient_typeI_of_scalar hp (show 0 < |f y| + 1 by positivity)
  intro x
  have he : metricScalarAt G x ≤ f x := by
    rw [← h.normalized]
    exact le_add_of_nonneg_right (normGradSqFun_nonneg _ _ _)
  exact he.trans ((hy (mem_univ x)).trans ((le_abs_self _).trans
    (le_add_of_nonneg_right zero_le_one)))

end RicciShrinker

end Paper
end AncientKRF
end
