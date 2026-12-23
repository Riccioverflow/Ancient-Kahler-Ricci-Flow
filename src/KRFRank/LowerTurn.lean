import KRFRank.SeparatedTurns
import KRFRank.ForcedPeriod

/-! # A weight at the minimum which returns at the second period is at most the second speed -/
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

variable {H : FastSlice h p q r} {S : ThreeSaddle H x a b d z e}



theorem TopSlow.lower_turn (D : TopSlow S t) {y : M}
    (hy : gradFun G f y = 0) (hmem : y ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) q)
    {w : Tw y} {s : ℝ} (hw : G.inner y w w = 1) (hw' : Weight G y w s)
    (hs : 0 < s) (ht : Real.cos (s*(2*Real.pi/t)) = 1) : s = t := by
  have hst := speed_bound D.pos hs.ne' ht
  rw [abs_of_pos hs] at hst
  by_contra hne
  have hl := lt_of_le_of_ne hst (Ne.symm hne)
  obtain ⟨k,_,hk⟩ := turn_of_positive D.pos hs ht
  obtain ⟨u,hu,hu',h₁,_⟩ := h.strict_gap hy hw hw' hs.ne'
  rw [abs_of_pos hs] at hu
  have hm : u ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) q := by
    unfold fixedComponent
    rw [connectedComponentIn_eq hmem,hk]
    exact fixed_multiple (action_fixed h.kahler hy _) hu k
  have he := (D.ends hu' hm).resolve_left (by
    intro h₀
    rw [h₀] at h₁
    exact h₁.not_ge (mul_le_mul_of_nonneg_left (H.range y).1 hs.le))
  have hq : y ∈ fixedComponent (action h.kahler f (2*Real.pi/s)) q := by
    have h₂ := h.extreme_component (p := q) (.inr fun v => (H.range v).2) he (2*Real.pi/s)
    unfold fixedComponent
    rw [connectedComponentIn_eq h₂,← connectedComponentIn_eq hu]
    exact fixed_mem (action_fixed h.kahler hy _)
  have hsgn : ReturnSign G q (2*Real.pi/s) 1 := by
    intro v c hv hv' hc
    rw [one_mul]
    by_contra! hn
    have hs' := speed_bound hs hn.ne hc
    rw [abs_of_neg hn] at hs'
    have hm' : -c = r := by
      have hb := H.bound _ _ _ hv hv'
      rw [abs_of_neg hn] at hb
      refine hb.eq_of_not_lt fun hh => ?_
      exact hl.not_ge (hs'.trans (D.greatest v _ hv (by rw [neg_neg]; exact hv') hh))
    apply D.not_fast
    have hct : Real.cos (c*(2*Real.pi/t)) = 1 := by
      obtain ⟨l,hl'⟩ := (Real.cos_eq_one_iff _).mp hc
      apply (Real.cos_eq_one_iff _).mpr
      refine ⟨(k:ℤ)*l,?_⟩
      rw [hk,mul_left_comm c,← hl',Int.cast_mul,Int.cast_natCast,mul_assoc]
    rw [← hm',neg_neg]
    exact hct
  have he' := hsgn.bound h one_ne_zero H.upper hq
  rw [one_mul,one_mul] at he'
  exact h₁.not_ge (mul_le_mul_of_nonneg_left (he.trans_le he') hs.le)



end Soliton
end AncientKRF
end
