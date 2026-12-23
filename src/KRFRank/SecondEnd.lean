import KRFRank.SixBetween

/-! # Additional endpoint connections force the slow speeds to be in the ratio one to two -/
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

theorem double_turn (ht : 0 < t) : Real.cos ((2*t)*(2*Real.pi/t)) = 1 := by
  rw [mul_assoc,mul_div_cancel₀ _ ht.ne']
  simpa only [Nat.cast_ofNat] using Real.cos_nat_mul_two_pi 2

omit [NeZero n] [ConnectedSpace M] in
theorem SixEnds.gap_pos (E : SixEnds H P Q x σ t L B) : σ*f P < σ*f Q := by
  linarith only [E.gap,H.pos]

omit [NeZero n] [ConnectedSpace M] in
theorem SixEnds.large (E : SixEnds H P Q x σ t L B) : t < B := E.low.trans_lt E.order

theorem SixEnds.avoid_double (E : SixEnds H P Q x σ t L B) : r ≠ 2*B := by
  intro he
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank E.first.first
  have ht := double_turn E.base.2.2.1
  have hr : Real.cos (σ*r*(2*Real.pi/B)) = 1 := by
    rw [he]
    rcases E.sign with h|h <;> simpa only [h,one_mul,neg_one_mul,neg_mul,Real.cos_neg] using ht
  have hh := E.simple_fast E.large E.first.right _ _ (unit_nonzero hv) hw hr
  exact E.base.2.2.2.ne' (mul_left_cancel₀ E.nonzero hh)

theorem SixEnds.second_end (E : SixEnds H P Q x σ t L B)
    (hm : Q ∈ fixedComponent (action h.kahler f (2*Real.pi/B)) P) :
    r = B+L ∧ 2*L = B ∧ L = t := by
  obtain ⟨z,c,hz,hp,hm',_,h₁,h₂,_,he⟩ := E.trade E.large E.first.right E.first.swap.first
  have heq := E.fast_unique E.large E.first.right E.upper E.gap_pos hm hz hp hm'
  subst z
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank
    (show 0 < Module.finrank ℝ (weightSpace G Q (-(σ*B))) by rw [h₁]; decide)
  have hg : r = B+L := by
    have hh := E.last.mem (unit_nonzero hv) hw
    rw [← mul_neg] at hh
    rcases hh with h|h|h
    · rw [neg_mul,← mul_neg] at h
      linarith only [mul_left_cancel₀ E.nonzero h,E.base.2.2.2]
    · exact (E.avoid_double (by linarith only [mul_left_cancel₀ E.nonzero h])).elim
    linarith only [mul_left_cancel₀ E.nonzero h]
  obtain ⟨u,hu,hu'⟩ := unit_of_weight_rank h₂
  have hb := E.base.2.2.1
  have hl := E.base.2.1
  have hlo := E.order
  have hB := (angle_at_period hb (.inr (abs_of_pos hb))).1
  have hc : Real.cos ((2*L)*(2*Real.pi/B)) = 1 := by
    rcases E.last.mem (unit_nonzero hu) hu' with h|h|h
    · rw [neg_mul,← mul_neg] at h
      rw [show c-L = -(2*L)-B by linarith only [hg,mul_left_cancel₀ E.nonzero h],
        cos_turn_diff hB,neg_mul,Real.cos_neg] at he
      exact he
    · rw [show c-L = -(2*L) by linarith only [hg,mul_left_cancel₀ E.nonzero h],
        neg_mul,Real.cos_neg] at he
      exact he
    rw [show c-L = -L-B by linarith only [hg,mul_left_cancel₀ E.nonzero h],
      cos_turn_diff hB,neg_mul,Real.cos_neg] at he
    have ht := speed_bound hb hl.ne' he
    rw [abs_of_pos hl] at ht
    exact (hlo.not_ge ht).elim
  have h₂L : 2*L = B := by
    have hpos : 0 < 2*L := by positivity
    have hlt : |2*L| < 2*B := by rw [abs_of_pos hpos]; linarith only [hlo]
    rw [← abs_of_pos hpos]
    exact (small_turn hb hlt hc).resolve_left hpos.ne'
  refine ⟨hg,h₂L,?_⟩
  rcases E.low.eq_or_lt with h|h
  · exact h.symm
  obtain ⟨w,hw,hw'⟩ := unit_of_weight_rank E.first.right
  have hret : Real.cos (σ*B*(2*Real.pi/L)) = 1 := by
    rw [← h₂L]
    rcases E.sign with e|e <;> simpa only [e,one_mul,neg_one_mul,neg_mul,Real.cos_neg] using double_turn hl
  have hh := E.simple_fast h E.first.swap.first _ _ (unit_nonzero hw) hw' hret
  exact (hlo.ne' (mul_left_cancel₀ E.nonzero hh)).elim


end Soliton
end AncientKRF
end
