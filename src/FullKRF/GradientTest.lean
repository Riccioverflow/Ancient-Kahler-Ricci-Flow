import FullKRF.ParallelAlong
import DifferentialGeometry.Geometry.Connection.TensorNabla.Connection.OneJet
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # Detection of tangent vectors by smooth scalar functions and symmetry of the gradient term -/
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
namespace FormPower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {f : Y → M}
  {v w : ∀ z, TangentSpace (𝓡 n) (f z)}
omit [SigmaCompactSpace M]

variable {p : Y}
attribute [local instance] localTwo localOne


open DifferentialGeometry.Geometry.Operator

theorem prescribed_gradient (G : SmoothRiemannianMetric (𝓡 n) M) {x : M}
    (v : TangentSpace (𝓡 n) x) :
    ∃ φ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ ∧ gradientFun G φ x = v := by
  obtain ⟨U,hu,hd⟩ := TensorNabla.exists_cov_eq_at (leviCivitaConnection G) x
    (0 : TangentSpace (𝓡 n) x) (ContinuousLinearMap.id ℝ _)
  obtain ⟨V,hv,_⟩ := TensorNabla.exists_cov_zero_at (leviCivitaConnection G) x v
  have hs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun z => G.inner z (U z) (V z)) :=
    Along.inner_smooth (f := id) (v := U) (w := V) U.contMDiff V.contMDiff G
  refine ⟨_,hs,?_⟩
  apply metric_test G
  intro w
  rw [inner_gradientFun]
  have h := (leviCivitaConnection_isMetricCompatible G).mvfderiv_inner w
    (U.contMDiff.mdifferentiable (by simp) x) (V.contMDiff.mdifferentiable (by simp) x)
  rw [hd,hu,hv,map_zero,zero_apply,add_zero] at h
  exact h.trans (G.symm x w v)

theorem grad_cov_symm (G : SmoothRiemannianMetric (𝓡 n) M) {x : M}
    {φ : M → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ) (u v : TangentSpace (𝓡 n) x) :
    G.inner x (leviCivitaConnection G (gradientFun G φ) x u) v =
      G.inner x (leviCivitaConnection G (gradientFun G φ) x v) u := by
  exact (hessFun_eq_cov_grad G hφ x u v).symm.trans
    ((hessFun_symm_of_boundaryless G hφ x u v).trans (hessFun_eq_cov_grad G hφ x v u))

end FormPower

end Paper
end AncientKRF
end
