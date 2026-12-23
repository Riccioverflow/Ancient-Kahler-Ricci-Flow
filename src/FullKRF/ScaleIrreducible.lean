import FullKRF.PointedFactor
import FullKRF.LimitEinstein
import KRFRank.BlockIrreducible

/-! # Time translation to a strictly negative slice preserves nonsplitting on Einstein factors -/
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

omit [SigmaCompactSpace M] [T2Space M] in
theorem noSplit_scale (h : NoCompactSplit G) {a : ℝ} (ha : 0 < a) :
    NoCompactSplit (scaleMetric a ha G) := by
  intro l m _ _ N X _ _ _ _ _ _ _ _ _ _ _ _ g k e he
  have hi := inv_pos.mpr ha
  apply h l m N X (scaleMetric a⁻¹ hi g) (scaleMetric a⁻¹ hi k) e
  rw [← scaleMetric_prod,← he]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [scaleMetric_inner,pullbackMetricCross_inner,pullbackMetricCross_inner,
    scaleMetric_inner,inv_mul_cancel_left₀ ha.ne']

namespace PointedFactor
variable (A : PointedFactor.{u} n κ)

theorem at_minus_one :
    ∃ a : ℝ, ∃ ha : 0 < a, A.F.S.metric (-1) = scaleMetric a ha A.g := by
  have hp := A.positive
  have hn : 0 < n := by have := A.lower; omega
  refine ⟨1+2*(A.scalar/n),by positivity,?_⟩
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have h : (A.F.S.metric (-1)).inner x v w =
      A.g.inner x v w - 2*(-1)*ricciTensor A.g x v w :=
    kappa_affine A.sol _ (by norm_num) x v w
  rw [h,A.einstein x v w,scaleMetric_inner]
  ring

end PointedFactor

end Paper
end AncientKRF
end
