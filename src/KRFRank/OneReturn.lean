import KRFRank.FourthSix

/-! # A returning speed larger than both saddle speeds occupies just one complex line -/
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

variable [ConnectedSpace M] {d z e m : ℕ}

variable {H : FastSlice h p q r} {y : M}

variable {c d : ℝ}

theorem RankFourPoint.one_return (D : RankFourPoint H x a b) (ht : a < t) (ht' : -b < t)
    (hy : gradFun G f y = 0)
    (hc : 0 < Module.finrank ℝ (weightSpace G y c))
    (hne : c ≠ 0) (hret : Real.cos (c*(2*Real.pi/t)) = 1) :
    Module.finrank ℝ (weightSpace G y 0) = 0 ∧ Module.finrank ℝ (weightSpace G y c) = 2 ∧
    ∀ w d, w ≠ 0 → Weight G y w d → Real.cos (d*(2*Real.pi/t)) = 1 → d = 0 ∨ d = c := by
  have hp := D.pos.trans ht
  have h₀ (σ : ℝ) : ReturnSign G x (2*Real.pi/t) σ := by
    intro w e hw he h₁
    rcases D.spectrum _ _ hw he with h₂|h₂|h₂
    · rw [h₂] at h₁
      have hg := speed_bound hp D.pos.ne' h₁
      rw [abs_of_pos D.pos] at hg
      exact (ht.not_ge hg).elim
    · rw [h₂] at h₁
      have hg := speed_bound hp D.neg.ne h₁
      rw [abs_of_neg D.neg] at hg
      exact (ht'.not_ge hg).elim
    rw [h₂,mul_zero]
  have hd : x ∉ fixedComponent (action h.kahler f (2*Real.pi/t)) y := by
    intro hm
    obtain ⟨v,hv,hv'⟩ := unit_of_weight_rank hc
    obtain ⟨z,hz,_,hh,_⟩ := h.strict_gap hy hv hv' hne
    have hz' : z ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) x := by
      unfold fixedComponent
      rw [← connectedComponentIn_eq hm]
      exact h.fixed_lift hy hp hne hret hz
    have h₁ := (h₀ c).bound h hne D.critical (fixed_flip (action_fixed h.kahler hy _) hm)
    have h₂ := (h₀ (-c)).bound h (neg_ne_zero.mpr hne) D.critical hz'
    linarith only [h₁,h₂,hh]
  have hl := h.fixed_bound hy D.critical hne hret hd
  have hr := D.rank
  obtain ⟨i,hi⟩ := even_weightSpace h.kahler y c
  obtain ⟨j,hj⟩ := even_weightSpace h.kahler y 0
  refine ⟨by omega,by omega,?_⟩
  intro w e hw he h₁
  by_contra! h₂
  have h₃ := h.fixed_pair_bound hy D.critical hd hne h₂.1 h₂.2.symm hret h₁
  obtain ⟨k,hk⟩ := even_weightSpace h.kahler y e
  by_cases hz : Module.finrank ℝ (weightSpace G y e) = 0
  · exact hw (weight_zero_of_rank hz _ he)
  omega


end Soliton
end AncientKRF
end
