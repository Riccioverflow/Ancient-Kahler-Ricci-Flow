import KRFRank.CriticalPeriod

/-! # Common period and the least nonzero speed -/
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

omit [ConnectedSpace M] [CompactSpace M] [NeZero n] in
theorem CriticalPeriod.turn (ht : CriticalPeriod G f t) (hx : gradFun G f x = 0)
    (ha : 0 < Module.finrank ℝ (weightSpace G x a)) :
    Real.cos (a*(2*Real.pi/t)) = 1 := by
  obtain ⟨u,hu,hw⟩ := unit_of_weight_rank ha
  exact ht.2 x hx _ _ (unit_nonzero hu) hw

omit [ConnectedSpace M] [CompactSpace M] [NeZero n] in
theorem CriticalPeriod.bound (ht : CriticalPeriod G f t) (hx : gradFun G f x = 0)
    (ha : 0 < Module.finrank ℝ (weightSpace G x a)) (hne : a ≠ 0) :
    t ≤ |a| := speed_bound ht.1 hne (ht.turn hx ha)

theorem RankFourPoint.least_speed (S : RankFourPoint H x a b) (hn : 6 ≤ n)
    (hl : Real.cos (a*(2*Real.pi/|b|)) ≠ 1)
    (hu : Real.cos (b*(2*Real.pi/|a|)) ≠ 1) :
    ∃ t, CriticalPeriod G f t ∧ ∀ y, gradFun G f y = 0 →
      f p < f y → f y < f q → f y ≠ f x →
        2 ≤ Module.finrank ℝ (weightSpace G y t) ∧
        2 ≤ Module.finrank ℝ (weightSpace G y (-t)) ∧
        ∀ w c, w ≠ 0 → Weight G y w c → c = t ∨ c = -t ∨ c = 0 := by
  obtain ⟨y,hy,hp,hq,hxy⟩ := H.not_three S.critical S.lower S.upper
  obtain ⟨t,ht,_,h₁,h₂,h₃,h₄⟩ := S.balanced_elsewhere hn hl hu hy hp hq hxy
  have ht' := S.period_of_balance hy ht h₁ h₂ h₃ h₄
  refine ⟨t,ht',?_⟩
  intro z hz hp' hq' hxz
  obtain ⟨s,hs,hb,g₁,g₂,g₃,g₄⟩ := S.balanced_elsewhere hn hl hu hz hp' hq' hxz
  have hs' := S.period_of_balance hz hs g₁ g₂ g₃ g₄
  have hst := ht'.bound hz (by omega : 0 < Module.finrank ℝ (weightSpace G z s)) hs.ne'
  have hts := hs'.bound hy (by omega : 0 < Module.finrank ℝ (weightSpace G y t)) ht.ne'
  rw [abs_of_pos hs] at hst
  rw [abs_of_pos ht] at hts
  have he := le_antisymm hts hst
  subst s
  refine ⟨g₃,g₄,?_⟩
  intro w c hw hc
  have hd := abs_le.mpr (hb w c hw hc)
  rcases small_turn ht (hd.trans_lt (by linarith only [ht])) (ht'.2 z hz w c hw hc) with h₀|h₀
  · exact .inr (.inr h₀)
  rcases abs_choice c with h|h
  · exact .inl (h.symm.trans h₀)
  exact .inr (.inl (by linarith only [h,h₀]))

theorem RankFourPoint.period (S : RankFourPoint H x a b) (hn : 6 ≤ n) :
    ∃ t, CriticalPeriod G f t := by
  by_cases hl : Real.cos (a*(2*Real.pi/|b|)) = 1
  · refine ⟨|b|,h.full_period S.critical (abs_pos.mpr S.neg.ne) ?_⟩
    intro w c hw hc
    rcases S.spectrum _ _ hw hc with e|e|e
    · rwa [e]
    · rw [e]
      exact (angle_at_period (abs_pos.mpr S.neg.ne) (.inr rfl)).1
    rw [e,zero_mul,Real.cos_zero]
  by_cases hu : Real.cos (b*(2*Real.pi/|a|)) = 1
  · refine ⟨|a|,h.full_period S.critical (abs_pos.mpr S.pos.ne') ?_⟩
    intro w c hw hc
    rcases S.spectrum _ _ hw hc with e|e|e
    · rw [e]
      exact (angle_at_period (abs_pos.mpr S.pos.ne') (.inr rfl)).1
    · rwa [e]
    rw [e,zero_mul,Real.cos_zero]
  obtain ⟨t,ht,_⟩ := S.least_speed hn hl hu
  exact ⟨t,ht⟩


end Soliton
end AncientKRF
end
