import FullKRF.PicTest
import FullKRF.PicParam

/-! # Normalization preserves the isotropic test and its sign -/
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

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

omit [SigmaCompactSpace M]

theorem sec_scale (G : SmoothRiemannianMetric (𝓡 n) M) (u v : Cx) (r s : ℝ) :
    sec G (r • u) (s • v) = (r^2*s^2) * sec G u v := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis G x
  obtain ⟨z,rfl⟩ := lift_onto he u
  obtain ⟨w,rfl⟩ := lift_onto he v
  have hl (a : ℝ) (q) : a • lift e q = lift e ((a:ℂ) • q) := by
    rw [lift_smul]
    simp only [Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_smul,add_zero]
    rfl
  rw [hl,hl,sec_lift,sec_lift]
  simp only [Form.sec,star_smul,Complex.star_def,Complex.conj_ofReal,
    Form.smul₁,Form.smul₂,Form.smul₃,Form.smul₄,Complex.re_ofReal_mul]
  ring

omit [T2Space M] in
theorem bil_scale (G : SmoothRiemannianMetric (𝓡 n) M) (u v : Cx) (r s : ℝ) :
    bil G (r • u) (s • v) = (r:ℂ) * s * bil G u v := by
  apply Complex.ext <;> simp [bil,smul_eq_mul] <;> ring

theorem test_scale (G : SmoothRiemannianMetric (𝓡 n) M) (α δ : ℝ) (u v : Cx) (r s : ℝ) :
    test G α δ (r • u) (s • v) = (r^2*s^2) * test G α δ u v := by
  have he (q : Cx) (a : ℝ) : mag G (a • q) = a^2 * mag G q :=
    weight_scale G x q.1 q.2 a
  rw [test,sec_scale,bil_scale,he,he,test]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

omit [T2Space M] in
theorem scale_unit (G : SmoothRiemannianMetric (𝓡 n) M) (h : u ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ mag G (r • u) = 1 := by
  have h' : 0 < weight G x u.1 u.2 := by
    rw [weight_pos_iff]
    by_contra! hs
    exact h (Prod.ext hs.1 hs.2)
  exact ⟨normalPair G x u.1 u.2,inv_pos.mpr (Real.sqrt_pos.mpr h'),normalPair_unit h'⟩

theorem negative_unit (hz : bil G u u = 0) (h : test G α δ u v < 0) :
    ∃ z w : Cx, mag G z = 1 ∧ mag G w = 1 ∧ bil G z z = 0 ∧ test G α δ z w < 0 := by
  have hu : u ≠ 0 := by
    intro he
    have hh := test_scale G α δ u v 0 1
    simp [he] at hh
    rw [he,hh] at h
    exact lt_irrefl _ h
  have hv : v ≠ 0 := by
    intro he
    have hh := test_scale G α δ u v 1 0
    simp [he] at hh
    rw [he,hh] at h
    exact lt_irrefl _ h
  obtain ⟨r,hr,hu'⟩ := scale_unit G hu
  obtain ⟨s,hs,hv'⟩ := scale_unit G hv
  refine ⟨_,_,hu',hv',by rw [bil_scale,hz,mul_zero],?_⟩
  rw [test_scale]
  exact mul_neg_of_pos_of_neg (by positivity) h

end Isotropic

end Paper
end AncientKRF
end
