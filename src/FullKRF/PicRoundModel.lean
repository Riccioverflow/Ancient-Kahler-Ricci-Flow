import FullKRF.PicSpaceForm

/-! # Complex sectional bounds for a normalized round limit -/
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

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open Matrix
open DifferentialGeometry.Geometry.Metric.Coordinates
omit [SigmaCompactSpace M]
variable {k : ℝ}

theorem Lower.arbitrary (h : Lower G k) (u v : Cx) :
    k * (mag G u * mag G v - ‖bil G (starVec u) v‖^2) ≤ sec G u v := by
  obtain ⟨E,he⟩ := exists_orthonormal_basis G x
  obtain ⟨z,rfl⟩ := lift_onto he u
  obtain ⟨w,rfl⟩ := lift_onto he v
  rw [mag_lift he,mag_lift he,← lift_star,bil_lift he,← space_sec,sec_lift]
  have hh := h.cone he z w
  have heq : (lowered (coordinates G E) k).sec z w =
      (coordinates G E).sec z w - k * (Isotropic.space _).sec z w := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sub,Complex.ofReal_mul,Form.sec_cast,Form.sec_cast,Form.sec_cast]
    simp only [lowered,difference,product,kn,diag_const,Isotropic.space,Complex.ofReal_div,
      Complex.ofReal_ofNat]
    ring
  rwa [heq,sub_nonneg] at hh

structure RoundModel (G : SmoothRiemannianMetric Iₙ M) (k : ℝ) : Prop where
  pos : 0 < k
  small : k ≤ 1
  gap : 1/(2*(n:ℝ)) < k
  scalar : ∀ y, metricScalarAt G y = (n:ℝ)/2
  einstein : ∀ y (a b : TangentSpace Iₙ y), ricciTensor G y a b = 1/2 * G.inner y a b
  lower : Lower G k
  op : ∀ y (a b c : TangentSpace Iₙ y), riemannOp (leviCivitaConnection G) y a b c =
    k • (G.inner y b c • a - G.inner y a c • b)

theorem RoundModel.riem_bound (h : RoundModel G k) {a b c : Tx}
    (ha : Real.sqrt (G.inner x a a) ≤ 2) (hb : Real.sqrt (G.inner x b b) ≤ 2)
    (hc : Real.sqrt (G.inner x c c) ≤ 2) :
    let z := riemannOp (leviCivitaConnection G) x a b c
    Real.sqrt (G.inner x z z) ≤ 16 := by
  have ht (d : Tx) (hd : Real.sqrt (G.inner x d d) ≤ 2) :
      |G.inner x d c| ≤ 4 := by
    apply (abs_inner_le_sqrt_mul_sqrt G x d c).trans
    exact (mul_le_mul hd hc (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)
  dsimp only
  rw [h.op,sqrt_inner_smul,abs_of_pos h.pos]
  apply le_trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) h.small)
  rw [sub_eq_add_neg]
  apply (sqrt_inner_add_le _ _ _ _).trans
  simp only [map_neg,neg_apply,neg_neg,sqrt_inner_smul]
  have h₁ := mul_le_mul (ht a ha) hb (Real.sqrt_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (ht b hb) ha (Real.sqrt_nonneg _) (by norm_num)
  linarith only [h₁,h₂]

end Deform

end Isotropic

end Paper
end AncientKRF
end
