import FullKRF.SymmetricCover
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # Recovering the compact dimension of a real shrinker model -/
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
omit [SigmaCompactSpace M]

theorem RealFactor.scalar (A : RealFactor.{u} n) (x : A.X) :
    metricScalarAt A.g x = (n:ℝ)/2 := by
  obtain ⟨e,he⟩ := Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis A.g x
  rw [metricScalarAt_eq_orthonormal_trace A.g x e he]
  have hd : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n :=
    finrank_euclideanSpace_fin
  simp [A.einstein,he,hd]
  ring

theorem RealPresentation.scalar (P : RealPresentation G) (x : M) :
    metricScalarAt G x = (P.k:ℝ)/2 := by
  obtain ⟨a,rfl⟩ := P.surj x
  rw [← metricScalarAt_localPull G P.projection P.localD a,P.pull,RealFactor.bar,
    metricScalarAt_productMetric,euclideanMetric_scalarCurvature,add_zero,P.N.scalar]

theorem RealPresentation.same_dim (P Q : RealPresentation G) :
    P.k = Q.k ∧ P.m = Q.m := by
  obtain ⟨a⟩ := (inferInstance : Nonempty P.N.X)
  let x := P.projection (a,0)
  have he : (P.k:ℝ) = Q.k := by linarith [P.scalar x,Q.scalar x]
  have hk : P.k = Q.k := by exact_mod_cast he
  have := P.dim
  have := Q.dim
  exact ⟨hk,by omega⟩

end Paper
end AncientKRF
end
