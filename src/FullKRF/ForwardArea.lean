import FullKRF.ForwardPinch

/-! # Quantitative PIC₂ on arbitrary complex pairs after rescaling -/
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

omit [SigmaCompactSpace M]
local notation "Idn" => Fin rnk
local notation "Rₓ" => metricScalarAt G x


open DifferentialGeometry.RicciFlow

theorem floor.scale (h : floor G s) {r : ℝ} (hr : 0 < r) :
    floor (scaleMetric r hr G) s := by
  intro x v
  rw [ricciTensor_scaleMetric,scaleMetric_inner,scalar_scale]
  refine le_trans (le_of_eq ?_) (h x v)
  field_simp

theorem Holds.area (hp : Holds G s) (hf : floor G s) (hs : 0 < s) (u v : Cx) :
    s^2 * (Rₓ) * (mag G u * mag G v - ‖bil G (starVec u) v‖^2) ≤ sec G u v := by
  obtain ⟨E,he⟩ := exists_orthonormal_basis G x
  have hc : ((coordinates G E).shift (-(s^2 * (Rₓ)))).PositiveCone := by
    apply of_ortho
    intro a b h
    rw [Form.shift_sec,h.first,h.second,h.perp,norm_zero,← sec_lift]
    have hu := (lift_balanced he a b).mpr h
    have hm := hp _ _ _ hu
    have h₁ := mul_le_mul_of_nonneg_left (hf.rho_bound _ hu.first) hs.le
    have h₂ := mul_le_mul_of_nonneg_left (hf.rho_bound _ hu.second) hs.le
    unfold pinch at hm
    linarith only [hm,h₁,h₂]
  obtain ⟨z,rfl⟩ := lift_onto he u
  obtain ⟨w,rfl⟩ := lift_onto he v
  have hh := hc z w
  rw [Form.shift_sec,neg_mul,← sub_eq_add_neg,sub_nonneg] at hh
  rw [mag_lift he,mag_lift he,← lift_star,bil_lift he,sec_lift]
  exact hh

end Deform
end Isotropic

end Paper
end AncientKRF
end
