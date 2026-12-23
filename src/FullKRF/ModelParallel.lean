import FullKRF.ModelAffine
import KRFRank.ModelCurvature

/-! # Parallel curvature on the normalized models -/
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

open Symmetry Whole
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Operator
variable {m : ℕ}

theorem KahlerPresentation.parallel (D : KahlerPresentation F J m) (ht : t ≤ 0) :
    ParallelCurvature (F.S.metric t) := by
  have hp := nabla_zero D.A.symmetric t ht
  rw [parallel_iff]
  intro p
  obtain ⟨⟨x,y⟩,rfl⟩ := D.e.surjective p
  refine (curvatureDerivativeNorm_pullbackMetricCross (F.S.metric t) D.e 1 (x,y)).symm.trans ?_
  rw [D.metric t ht,norm_iff]
  apply ContinuousMultilinearMap.ext
  intro w
  have hflat (z : CSpace (m-D.k)) (v : Fin 4 → TangentSpace 𝓘(ℝ,CSpace (m-D.k)) z) :
      metricRm04At euclideanMetric z v = 0 := by rw [euclideanMetric_metricRm04At_eq_zero]; rfl
  have hh : curvCovDeriv (D.A.flow.S.metric t) 1 x = 0 := hp x
  rw [curvCovDeriv_prod_fst _ _ hflat,hh]
  rfl

theorem InKahlerModels.parallel (h : InKahlerModels G J m κ) : ParallelCurvature G := by
  obtain ⟨_,F,rfl,_,_,⟨D⟩⟩ := h
  exact D.parallel le_rfl

end Paper
end AncientKRF
end
