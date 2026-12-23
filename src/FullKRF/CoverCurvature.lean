import FullKRF.RealTensor
import FullKRF.SymmetricCover
import KRFRank.ProductBounds
import KRFRank.ParallelScalar
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback

/-! # Curvature is parallel downstairs at a single symmetric product slice -/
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

open Symmetry
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Operator

omit [SigmaCompactSpace M] in
theorem SymmetricCover.parallel (P : SymmetricCover G) :
    ParallelCurvature G := by
  rw [parallel_iff]
  intro p
  obtain ⟨⟨x,y⟩,rfl⟩ := P.surj p
  refine (curvDerivNorm_localPullMetric G P.projection P.localD 1 (x,y)).symm.trans ?_
  rw [P.pull,norm_iff]
  apply ContinuousMultilinearMap.ext
  intro w
  have hflat (z : EuclideanSpace ℝ (Fin P.m)) (v : Fin 4 → TangentSpace (𝓡 P.m) z) :
      metricRm04At euclideanMetric z v = 0 := by rw [euclideanMetric_metricRm04At_eq_zero]; rfl
  have hh : curvCovDeriv P.N.g 1 x = 0 := P.N.symm.parallel x
  rw [curvCovDeriv_prod_fst _ _ hflat,hh]
  rfl

end Paper
end AncientKRF
end
