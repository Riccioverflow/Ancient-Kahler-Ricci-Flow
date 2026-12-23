import FullKRF.PicMixedPlane
import FullKRF.PicStrict
import FullKRF.TangentOperator

/-! # Complex sectional curvature of a positive space form on a balanced pair -/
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

open Symmetry TwoPlanes KahlerIdentities CurvatureTrace
open DifferentialGeometry.Geometry.Operator
open Isotropic Isotropic.Deform
omit [SigmaCompactSpace M]

theorem strict_at_space_form (x : M) {k : ℝ} (hk : 0 < k)
    (hR : ∀ a b c : TangentSpace (𝓡 n) x, operator G x a b c =
      k • (G.inner x b c • a - G.inner x a c • b))
    (u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x)
    (h : Balanced G u v) : 0 < sec G u v := by
  have hh (a b c d : TangentSpace (𝓡 n) x) : paperRm G x a b c d =
      k * (G.inner x a c * G.inner x b d - G.inner x a d * G.inner x b c) := by
    rw [paperRm,eq_inner_riem]
    change -(G.inner x d (operator G x a b c)) = _
    rw [hR,map_smul,map_sub,map_smul,map_smul,G.symm x d a,G.symm x d b]
    simp only [smul_eq_mul]
    ring
  have h₁ : G.inner x u.1 v.1 + G.inner x u.2 v.2 = 0 := by
    simpa [bil,starVec] using congrArg Complex.re h.perp
  have h₂ : G.inner x u.1 v.2 - G.inner x u.2 v.1 = 0 := by
    simpa [bil,starVec,sub_eq_add_neg] using congrArg Complex.im h.perp
  have he : sec G u v = k * (mag G u * mag G v -
      (G.inner x u.1 v.1 + G.inner x u.2 v.2)^2 -
      (G.inner x u.1 v.2 - G.inner x u.2 v.1)^2) := by
    rw [sec_combine]
    simp only [combine,hh,mag,G.symm x v.1 u.1,G.symm x v.1 u.2,G.symm x v.2 u.1,
      G.symm x v.2 u.2,G.symm x v.2 v.1,G.symm x u.2 u.1]
    ring
  rw [he,h₁,h₂,h.first,h.second]
  simpa using hk

end Paper
end AncientKRF
end
