import FullKRF.RealDecomposition
import FullKRF.ShrinkFactors
import FullKRF.ParallelCover

/-! # Parallel curvature of a product of ancient flows -/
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
open Factor Symmetry
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

theorem FlowSplit.parallel (S : FlowSplit F) (ht : t ≤ 0)
    (ha : ParallelCurvature (S.A.flow.S.metric t))
    (hb : ParallelCurvature (S.B.flow.S.metric t)) :
    ParallelCurvature (F.S.metric t) := by
  rw [parallel_iff]
  intro p
  obtain ⟨⟨x,y⟩,rfl⟩ := S.e.surjective p
  refine (curvatureDerivativeNorm_pullbackMetricCross (F.S.metric t) S.e 1 (x,y)).symm.trans ?_
  rw [S.metric t ht,norm_iff]
  apply ContinuousMultilinearMap.ext
  intro w
  have h₁ : curvCovDeriv (S.A.flow.S.metric t) 1 x = 0 := ha x
  have h₂ : curvCovDeriv (S.B.flow.S.metric t) 1 y = 0 := hb y
  rw [curvCovDeriv_prod_apply,h₁,h₂]
  exact add_zero _

theorem FlowSplit.smaller (S : FlowSplit F) : S.k < n ∧ S.l < n := by
  have := S.left
  have := S.right
  have := S.dim
  omega

end Paper
end AncientKRF
end
