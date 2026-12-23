import FullKRF.ChartScalar
import FullKRF.TangentOperator
import FullKRF.FactorFrame

/-! # Tangent coordinates of a model chart at an arbitrary interior point -/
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

open PointedFactor CurvatureTrace
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
namespace ModelChart
omit [SigmaCompactSpace M]
variable {m : ℕ} {ε : ℝ} {x : M} (D : ModelChart G J x m κ ε) (z : D.C.U)

def T : Space n ≃ₗ[ℝ] Space n :=
  (D.C.φ.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv

theorem T_apply (v : Space n) : D.T z v = mfderiv (𝓡 n) (𝓡 n) D.C.φ z v :=
  DFunLike.congr_fun (D.C.φ.mfderivToContinuousLinearEquiv_coe (by simp)) v

theorem T_metric (v w : Space n) :
    D.H.inner (D.C.φ z).val (D.T z v) (D.T z w) = D.C.pulled.inner z v w := by
  rw [T_apply,T_apply,PointedComparison.pulled,pullbackMetricCross_inner]
  rfl

theorem ref_metric (v w : Space n) :
    D.C.reference.inner z v w = metricScalarAt G x * G.inner z.val v w := by
  rw [PointedComparison.reference,SmoothRiemannianMetric.restrictOpen_inner,scaleMetric_inner]

theorem T_curv (u v w : Space n) :
    D.T z (operator D.C.pulled z u v w) =
    operator D.H (D.C.φ z).val (D.T z u) (D.T z v) (D.T z w) := by
  have h := riemannOp_restrictOpen D.H D.C.V (D.C.φ z)
    (D.T z u) (D.T z v) (D.T z w)
  simp only [mfderiv_subtype_val_apply] at h
  have hh := riemannOp_pullbackMetricCross (D.H.restrictOpen D.C.V) D.C.φ z u v w
  simp only [← D.T_apply] at hh
  exact hh.trans h

theorem ref_curv (u v w : Space n) :
    operator D.C.reference z u v w = (show Space n from operator G z.val u v w) := by
  have h := riemannOp_restrictOpen
    (scaleMetric (metricScalarAt G x) D.positive G) D.C.U z u v w
  simp only [mfderiv_subtype_val_apply,riemannOp_scaleMetric] at h
  exact h

end ModelChart

end Paper
end AncientKRF
end
