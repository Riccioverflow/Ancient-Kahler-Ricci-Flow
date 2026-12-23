import KRFRank.SpectrumStep

/-! # The trace gap from a strictly ordered matching of all weights -/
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

variable [CompactSpace M]

open EntropyRigidity
variable [NeZero n]


theorem spectral_drop (ha : a ≠ 0) (hl : a*b < a*θ)
    (hc : Real.cos ((b-θ)*(2*Real.pi/|a|)) = 1) : a^2 ≤ a*(θ-b) := by
  have hn : b-θ ≠ 0 := sub_ne_zero.mpr (fun he => hl.ne (by rw [he]))
  have hh := speed_bound (abs_pos.mpr ha) hn hc
  have hp : 0 < a * (θ-b) := by rw [mul_sub]; exact sub_pos.mpr hl
  rw [← abs_of_pos hp,abs_mul,abs_sub_comm θ b,← sq_abs,sq]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

theorem StrictShrinker.spectrum_gap (h : StrictShrinker G J f)
    (hx : gradFun G f x = 0) (hv : G.inner x v v = 1)
    (hw : Weight G x v a) (ha : a ≠ 0) :
    ∃ y ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x,
      gradFun G f y = 0 ∧ a*f x < a*f y ∧ n*a^2 ≤ a*(f y-f x) := by
  obtain ⟨e,c,he,hc⟩ := weight_basis h.kahler h.positive x
  obtain ⟨y,hy,hy',hl,_,hm⟩ := h.spectrum_step hx hv hw (σ := a) (mul_self_pos.mpr ha) he hc
  obtain ⟨d,b,hd,hb⟩ := weight_basis h.kahler h.positive y
  obtain ⟨ρ,hρ⟩ := hm d b hd hb
  have hh : ∑ _i : Fin Rk, a^2 ≤ ∑ i, a*(c i - b (ρ i)) :=
    Finset.sum_le_sum fun i _ => spectral_drop ha (hρ i).1 (hρ i).2
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,
    Finset.sum_sub_distrib,Equiv.sum_comp ρ b] at hh
  have heq : (Rk : ℝ) = n := by rw [finrank_euclideanSpace_fin]
  rw [heq] at hh
  refine ⟨y,hy,hy',hl,?_⟩
  rw [← critical_scalar h.normalized hy',← critical_scalar h.normalized hx,
    weight_trace hd hb,weight_trace he hc]
  linarith only [hh]

end Soliton
end AncientKRF
end
