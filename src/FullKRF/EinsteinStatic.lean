import FullKRF.RealData
import DifferentialGeometry.Geometry.Operator.Hessian.Basic
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic

/-! # The constant potential of a normalized Einstein metric -/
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

open DifferentialGeometry.Geometry.Operator

omit [SigmaCompactSpace M] in
theorem constant_hess (G : SmoothRiemannianMetric (𝓡 n) M) (a : ℝ) (x : M)
    (v w : TangentSpace (𝓡 n) x) : hessFun G (fun _ => a) x v w = 0 := by
  have hz : hessFun G (fun _ => (0 : ℝ)) x = 0 := by
    have h := congrFun (hessFun_smul G 0 (fun _ => (1:ℝ))) x
    change hessFun G (0 : M → ℝ) x = 0
    simpa using h
  have h := hessFun_add_const G (ContMDiffMap.const 0) a x v w
  change hessFun G (fun _ => 0+a) x v w = hessFun G (fun _ => 0) x v w at h
  rw [zero_add,hz] at h
  exact h

theorem RicciShrinker.of_einstein (hc : RiemannianMetricComplete G)
    (he : ∀ x (v w : TangentSpace (𝓡 n) x), ricciTensor G x v w = 1/2 * G.inner x v w) :
    RicciShrinker G (ContMDiffMap.const ((n:ℝ)/2)) := by
  refine ⟨hc,?_,?_⟩
  · intro x v w
    change ricciTensor G x v w + hessFun G (fun _ => (n:ℝ)/2) x v w = _
    rw [he,constant_hess,add_zero]
  intro x
  have hs : metricScalarAt G x = (n:ℝ)/2 := by
    obtain ⟨e,h⟩ := Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis G x
    rw [metricScalarAt_eq_orthonormal_trace G x e h]
    have hd : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin
    simp [he,h,hd]
    ring
  change metricScalarAt G x + normGradSqFun G (fun _ => (n:ℝ)/2) x = (n:ℝ)/2
  rw [hs,normGradSqFun,gradFun_const,map_zero,add_zero]

end Paper
end AncientKRF
end
