import KRFRank.LargeReturn

/-! # All interior critical points of real Hessian rank four have the same value -/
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


variable {y : M}

theorem FastSlice.two_links (H : FastSlice h p q r) (hx : gradFun G f x = 0)
    (hp : f p < f x) (hq : f x < f q)
    (hz : Module.finrank ℝ (weightSpace G x 0)+4 = n) :
    ∃ a b, 0 < a ∧ b < 0 ∧
      Module.finrank ℝ (weightSpace G x a) = 2 ∧
      Module.finrank ℝ (weightSpace G x b) = 2 ∧
      (∀ w c, w ≠ 0 → Weight G x w c → c = a ∨ c = b ∨ c = 0) ∧
      q ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x ∧
      p ∈ fixedComponent (action h.kahler f (2*Real.pi/|b|)) x := by
  obtain ⟨a,b,_,_,_,_,_,_,ha,hb,_,_,h₁,h₂,h₃,h₄⟩ := H.saddle_ranks hx hp hq
  have hl := three_ranks h x ha hb
  exact ⟨a,b,ha,hb,by omega,by omega,three_spectrum h ha hb (by omega),h₁,h₂⟩

theorem FastSlice.large_balance (H : FastSlice h p q r)
    (hn : 6 ≤ n) (hx : gradFun G f x = 0) (hp : f p < f x) (hq : f x < f q)
    (hy : gradFun G f y = 0) (hp' : f p < f y) (hq' : f y < f q)
    (hz : Module.finrank ℝ (weightSpace G x 0)+4 = n)
    (hz' : Module.finrank ℝ (weightSpace G y 0)+4 = n) (hne : f y ≠ f x) :
    f x = (n:ℝ)/2 := by
  obtain ⟨a,b,ha,hb,h₁,h₂,hs,_,_⟩ := H.two_links hx hp hq hz
  obtain ⟨u,v,hu,hv,_,_,ht,hu',hv'⟩ := H.two_links hy hp' hq' hz'
  have he : a = -b := by
    by_contra hne'
    rcases Ne.lt_or_gt hne' with hl|hl
    · have hr : ReturnSign G x (2*Real.pi/|b|) (-1) := by
        intro w c hw hc hc'
        rw [neg_one_mul,neg_nonneg]
        rcases hs w c hw hc with h₀|h₀|h₀
        · rw [h₀] at hc'
          have hh := speed_bound (abs_pos.mpr hb.ne) ha.ne' hc'
          rw [abs_of_neg hb,abs_of_pos ha] at hh
          exact (hl.not_ge hh).elim
        · exact h₀.trans_le hb.le
        exact h₀.le
      apply hne
      refine h.large_return (p := q) hx hy hb.ne (by omega) hr (by simpa using hq) ?_
      intro w c hw hc hc'
      rw [neg_one_mul,neg_lt_zero] at hc'
      rcases ht w c hw hc with h₀|h₀|h₀
      · rwa [h₀]
      · linarith only [hc',hv,h₀]
      linarith only [hc',h₀]
    have hr : ReturnSign G x (2*Real.pi/|a|) 1 := by
      intro w c hw hc hc'
      rw [one_mul]
      rcases hs w c hw hc with h₀|h₀|h₀
      · exact ha.le.trans_eq h₀.symm
      · rw [h₀] at hc'
        have hh := speed_bound (abs_pos.mpr ha.ne') hb.ne hc'
        rw [abs_of_pos ha,abs_of_neg hb] at hh
        exact (hl.not_ge hh).elim
      exact h₀.ge
    apply hne
    refine h.large_return (p := p) hx hy ha.ne' (by omega) hr (by simpa using hp) ?_
    intro w c hw hc hc'
    rw [one_mul] at hc'
    rcases ht w c hw hc with h₀|h₀|h₀
    · linarith only [hc',hu,h₀]
    · rwa [h₀]
    linarith only [hc',h₀]
  rw [three_trace h hx ha hb hs,h₁,h₂,he]
  ring

theorem FastSlice.large_unique (H : FastSlice h p q r)
    (hn : 6 ≤ n) (hx : gradFun G f x = 0) (hp : f p < f x) (hq : f x < f q)
    (hy : gradFun G f y = 0) (hp' : f p < f y) (hq' : f y < f q)
    (hz : Module.finrank ℝ (weightSpace G x 0)+4 = n)
    (hz' : Module.finrank ℝ (weightSpace G y 0)+4 = n) : f y = f x := by
  by_contra hne
  exact hne ((H.large_balance hn hy hp' hq' hx hp hq hz' hz (Ne.symm hne)).trans
    (H.large_balance hn hx hp hq hy hp' hq' hz hz' hne).symm)


end Soliton
end AncientKRF
end
