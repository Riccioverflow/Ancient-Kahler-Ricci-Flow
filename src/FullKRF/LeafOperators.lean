import FullKRF.LeafDifferential
import FullKRF.TangentOperator

/-! # Orthogonal tangent projections of a singled-out compact leaf -/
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
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace LeafProduct
omit [SigmaCompactSpace M]
section
omit [T2Space M]
variable (P : LeafProduct G) (x : M)

def splitT : TangentSpace (𝓡 n) x ≃ₗ[ℝ]
    TangentSpace ((𝓡 P.d).prod (𝓡 P.l)) (P.e.symm x) :=
  (P.e.symm.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv

theorem splitT_apply (v : TangentSpace (𝓡 n) x) :
    P.splitT x v = mfderiv (𝓡 n) ((𝓡 P.d).prod (𝓡 P.l)) P.e.symm x v := by
  exact DFunLike.congr_fun (P.e.symm.mfderivToContinuousLinearEquiv_coe (by simp)) v

def pr : TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 P.d) (P.e.symm x).1 :=
  (LinearMap.fst ℝ _ _).comp (P.splitT x).toLinearMap

def inc : TangentSpace (𝓡 P.d) (P.e.symm x).1 →ₗ[ℝ] TangentSpace (𝓡 n) x :=
  (P.splitT x).symm.toLinearMap.comp (LinearMap.inl ℝ _ _)

theorem splitT_inc (v : TangentSpace (𝓡 P.d) (P.e.symm x).1) :
    P.splitT x (P.inc x v) = (v,0) := (P.splitT x).apply_symm_apply (v,0)

theorem pr_inc (v : TangentSpace (𝓡 P.d) (P.e.symm x).1) :
    P.pr x (P.inc x v) = v := congrArg Prod.fst (P.splitT_inc x v)

end
variable (P : LeafProduct G) (x : M)

theorem inverse_metric : pullbackMetricCross (P.g.prod P.h) P.e.symm = G := by
  rw [← P.metric,pullbackMetricCross_trans,Diffeomorph.symm_trans_self,pullbackMetricCross_refl]

theorem split_inner (v w : TangentSpace (𝓡 n) x) :
    G.inner x v w = P.g.inner (P.e.symm x).1 (P.splitT x v).1 (P.splitT x w).1 +
      P.h.inner (P.e.symm x).2 (P.splitT x v).2 (P.splitT x w).2 := by
  conv_lhs => rw [← P.inverse_metric]
  rw [pullbackMetricCross_inner,SmoothRiemannianMetric.prod_inner,splitT_apply,splitT_apply]

theorem adjoint (v : TangentSpace (𝓡 P.d) (P.e.symm x).1) (w : TangentSpace (𝓡 n) x) :
    G.inner x (P.inc x v) w = P.g.inner (P.e.symm x).1 v (P.pr x w) := by
  rw [P.split_inner,P.splitT_inc]
  simp only [map_zero,zero_apply,add_zero]
  rfl

theorem iso (v w : TangentSpace (𝓡 P.d) (P.e.symm x).1) :
    G.inner x (P.inc x v) (P.inc x w) = P.g.inner (P.e.symm x).1 v w := by
  rw [P.adjoint,P.pr_inc]

theorem contract (v : TangentSpace (𝓡 n) x) :
    P.g.inner (P.e.symm x).1 (P.pr x v) (P.pr x v) ≤ G.inner x v v := by
  rw [P.split_inner]
  exact le_add_of_nonneg_right (metric_inner_self_nonneg _ _ _)

end LeafProduct

end Paper
end AncientKRF
end
