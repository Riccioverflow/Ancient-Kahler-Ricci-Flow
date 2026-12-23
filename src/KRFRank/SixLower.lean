import KRFRank.SixEnds

/-! # The largest descending speed of any intermediate critical point -/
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
open Newton
variable {c d k l s : ℝ}
variable {P Q z : M} {L B : ℝ}

theorem SixEnds.period (E : SixEnds H P Q x σ t L B) : CriticalPeriod G f t := by
  have hp := E.saddle.pos
  apply h.full_period E.saddle.critical hp
  intro w c hw hc
  rcases E.saddle.spectrum _ _ hw hc with e|e|e
  · rw [e]
    exact (angle_at_period hp (.inr (abs_of_pos hp))).1
  · rw [e,neg_mul,Real.cos_neg]
    exact (angle_at_period hp (.inr (abs_of_pos hp))).1
  rw [e,zero_mul,Real.cos_zero]

theorem SixEnds.lower_bound (E : SixEnds H P Q x σ t L B)
    (hy : gradFun G f y = 0) (hc : 0 < Module.finrank ℝ (weightSpace G y c))
    (hneg : σ*c < 0) : σ*f P ≤ σ*f y + 8*(σ*c) := by
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank hc
  obtain ⟨z,k,_,_,hk,he⟩ := h.sharp_step hy hv hw (right_ne_zero_of_mul hneg.ne)
  have hd := E.dim
  have hk' : (8:ℝ) ≤ 2*k := by exact_mod_cast (show 8 ≤ 2*k by omega)
  linarith only [(E.range z).1,mul_le_mul_of_nonpos_right hk' hneg.le,
    congrArg (fun t : ℝ => σ*t) he]

theorem SixEnds.lower_extreme (E : SixEnds H P Q x σ t L B)
    (hy : gradFun G f y = 0) (hp : σ*f P < σ*f y) (hq : σ*f y < σ*f Q) :
    ∃ s, (s = t ∨ s = L ∨ s = B) ∧
      0 < Module.finrank ℝ (weightSpace G y (-(σ*s))) ∧
      (∀ v c, v ≠ 0 → Weight G y v c → -s ≤ σ*c) ∧
      y ∈ fixedComponent (action h.kahler f (2*Real.pi/s)) P := by
  obtain ⟨c,v,hv,hw,hc,h₁,h₂,_⟩ := H.end_direction (z := P) hy
    (neg_ne_zero.mpr E.nonzero) (by simpa only [neg_mul,neg_lt_neg_iff] using hp)
    (fun z => by simpa only [neg_mul,neg_le_neg_iff] using (E.range z).1)
  rw [neg_mul,neg_pos] at hc
  have hr := weight_rank_pos hv hw
  have he : |c| = -(σ*c) := by rw [← abs_of_neg hc,abs_mul,E.abs_sign,one_mul]
  have he' : σ * |c| = -c := by rw [he,mul_neg,E.twice]
  refine ⟨|c|,?_,by rwa [he',neg_neg],?_,fixed_flip (action_fixed h.kahler hy _) h₂⟩
  · rcases (E.period.bound hy hr (right_ne_zero_of_mul hc.ne)).eq_or_lt with h₃|h₃
    · exact .inl h₃.symm
    have hne : P ≠ y := fun e => hp.ne (by rw [e])
    obtain ⟨_,hh,_⟩ := E.saddle.opposite_fast h₃ (by rwa [neg_neg]) hy hr E.lower h₂ hne
    rw [← he'] at hh
    have hlt : |c| < r := by
      linarith only [E.lower_bound hy hr hc,E.gap,he,hq]
    right
    obtain ⟨v',hv',hw'⟩ := unit_of_weight_rank (by rw [hh]; decide :
      0 < Module.finrank ℝ (weightSpace G P (σ * |c|)))
    rcases E.first.mem (unit_nonzero hv') hw' with h₄|h₄|h₄
    · exact (hlt.ne (mul_left_cancel₀ E.nonzero h₄)).elim
    · exact .inl (mul_left_cancel₀ E.nonzero h₄)
    exact .inr (mul_left_cancel₀ E.nonzero h₄)
  intro v' d hv' hw'
  rw [he,neg_neg]
  simpa only [neg_mul,neg_le_neg_iff] using h₁ v' d hv' hw'


end Soliton
end AncientKRF
end
