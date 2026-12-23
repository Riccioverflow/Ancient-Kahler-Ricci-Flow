import KRFRank.AngleEndpoint

/-! # From a uniform bound on the coefficient sphere to strict comparison everywhere -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}


variable {ι : Type} [Fintype ι] [DecidableEq ι] {δ : ℝ}
  {e : ι → TangentSpace (𝓡 n) x}


variable {α : ι → ℝ} {B : ι → ι → ℝ}

omit [DecidableEq ι] [T2Space M] in
theorem frameQuad_smul (c : ι → ℝ) (r : ℝ) (B : ι → ι → ℝ) :
    frameQuad (r • c) B = r^2 * frameQuad c B := by
  simp only [frameQuad_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem PhaseFrame.strict (H : PhaseFrame G J A p α σ B δ x e)
    (hd : 0 < δ) (c : ι → ℝ) (hc : c ≠ 0) :
    frameQuad c B < σ * frameQuad c (frameRic G e) := by
  have hs := H.bound (‖c‖⁻¹ • c) (norm_smul_inv_norm hc)
  rw [frameQuad_smul,frameQuad_smul,mul_left_comm σ] at hs
  exact lt_of_mul_lt_mul_left ((lt_add_of_pos_left _ hd).trans_le hs) (sq_nonneg _)

omit [DecidableEq ι] in
theorem strict_hess_compare {y : M} {d : ι → Tw y}
    (hs : gradientRicciSoliton G f 1) {c : ι → ℝ}
    (hi : G.inner x (combination e c) (combination e c) =
      G.inner y (combination d c) (combination d c))
    (hc : frameQuad c (σ • frameRic G e) < σ * frameQuad c (frameRic G d)) :
    σ * hessFun G f y (combination d c) (combination d c) <
      σ * hessFun G f x (combination e c) (combination e c) := by
  rw [map_smul,smul_eq_mul,frameRic_quad,frameRic_quad] at hc
  have h₁ := hs x (combination e c) (combination e c)
  have h₂ := hs y (combination d c) (combination d c)
  rw [hi] at h₁
  linarith only [hc,congrArg (σ * ·) h₁,congrArg (σ * ·) h₂]

end Soliton
end AncientKRF
end
