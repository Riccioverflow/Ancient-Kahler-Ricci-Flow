import KRFRank.TwoReturns

/-! # A saddle with equal extreme speeds when an endpoint has only two different weights -/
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

structure SymmetricSaddle (G : SmoothRiemannianMetric I₁ M) (x : M) (t : ℝ) : Prop where
  pos : 0 < t
  plus : 2 ≤ Module.finrank ℝ (weightSpace G x t)
  minus : 2 ≤ Module.finrank ℝ (weightSpace G x (-t))
  bound : ∀ w c, w ≠ 0 → Weight G x w c → |c| ≤ t

variable {z : M}

theorem FastSlice.two_period (H : FastSlice h p q r)
    (hx : gradFun G f x = 0) (hz : gradFun G f z = 0)
    (ha : a ≠ 0) (hl : a*f x < a*f z) (he : ∀ y, a*f y ≤ a*f z)
    (hp : 0 < Module.finrank ℝ (weightSpace G x a))
    (hm : 0 < Module.finrank ℝ (weightSpace G x (-a)))
    (hb : ∀ w c, w ≠ 0 → Weight G x w c → |c| ≤ |a|)
    (hs : ∀ w c, w ≠ 0 → Weight G z w c → c = s ∨ c = b) :
    CriticalPeriod G f |a| := by
  obtain ⟨c,d,_,_,hne,_,hc,hd,h₁,h₂⟩ := H.two_returns hx hz ha hl he hp hm hb
  obtain ⟨u,hu,hu'⟩ := unit_of_weight_rank hc
  obtain ⟨v,hv,hv'⟩ := unit_of_weight_rank hd
  apply h.full_period hz (abs_pos.mpr ha)
  intro w e hw he'
  rcases hs _ _ hw he' with eq|eq <;>
    rcases hs _ _ (unit_nonzero hu) hu' with hh|hh <;>
    rcases hs _ _ (unit_nonzero hv) hv' with hk|hk <;> grind

theorem SymmetricSaddle.period (D : SymmetricSaddle G x t) (H : FastSlice h p q r)
    (hx : gradFun G f x = 0) (hz : gradFun G f z = 0) (hl : σ*f x < σ*f z)
    (he : ∀ y, σ*f y ≤ σ*f z)
    (hs : ∀ w c, w ≠ 0 → Weight G z w c → c = a ∨ c = b) :
    CriticalPeriod G f t := by
  have hσ : σ ≠ 0 := fun e => (by rw [e,zero_mul,zero_mul] at hl; exact lt_irrefl _ hl)
  have hm := D.minus
  have hp := D.plus
  have ht := D.pos
  rcases hσ.lt_or_gt with hn|hn
  · have he' (y) : -t*f y ≤ -t*f z :=
      mul_le_mul_of_nonpos_left (le_of_mul_le_mul_left
        (by rw [neg_mul,neg_mul]; exact neg_le_neg (he y)) (neg_pos.mpr hn)) (neg_nonpos.mpr ht.le)
    have hl' : -t*f x < -t*f z :=
      mul_lt_mul_of_neg_left (lt_of_mul_lt_mul_left
        (by rw [neg_mul,neg_mul]; exact neg_lt_neg hl) (neg_nonneg.mpr hn.le)) (neg_neg_of_pos ht)
    have h₀ := H.two_period hx hz (neg_ne_zero.mpr ht.ne') hl' he' (by omega)
      (by rw [neg_neg]; omega) (by rw [abs_neg,abs_of_pos ht]; exact D.bound) hs
    rwa [abs_neg,abs_of_pos ht] at h₀
  have he' (y) : t*f y ≤ t*f z :=
    mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left (he y) hn) ht.le
  have hl' : t*f x < t*f z :=
    mul_lt_mul_of_pos_left (lt_of_mul_lt_mul_left hl hn.le) ht
  have h₀ := H.two_period hx hz ht.ne' hl' he' (by omega) (by omega)
    (by rw [abs_of_pos ht]; exact D.bound) hs
  rwa [abs_of_pos ht] at h₀

omit [ConnectedSpace M] [CompactSpace M] [NeZero n] in
theorem SymmetricSaddle.same (D : SymmetricSaddle G x t) (D' : SymmetricSaddle G y s)
    (hx : gradFun G f x = 0) (hy : gradFun G f y = 0)
    (ht : CriticalPeriod G f t) (hs : CriticalPeriod G f s) : t = s := by
  have hp := D.plus
  have hq := D'.plus
  have h₁ := ht.bound hy (by omega : 0 < Module.finrank ℝ (weightSpace G y s)) D'.pos.ne'
  have h₂ := hs.bound hx (by omega : 0 < Module.finrank ℝ (weightSpace G x t)) D.pos.ne'
  rw [abs_of_pos D'.pos] at h₁
  rw [abs_of_pos D.pos] at h₂
  exact le_antisymm h₁ h₂


omit [ConnectedSpace M] [CompactSpace M] [NeZero n] in
theorem SymmetricSaddle.offset (D : SymmetricSaddle G x t)
    (hn : n = 6) (h : StrictShrinker G J f) (hx : gradFun G f x = 0)
    (hz : Module.finrank ℝ (weightSpace G x 0) = 0) (ht : CriticalPeriod G f t) :
    (f x = 3-2*t ∧ coeff G x 3 = -t^3) ∨ (f x = 3+2*t ∧ coeff G x 3 = t^3) := by
  refine h.balanced_six hn hx D.pos hz D.plus D.minus ?_
  intro w c hw hc
  have h₀ := (D.bound w c hw hc).trans_lt (by linarith only [D.pos] : t < 2*t)
  rcases small_turn D.pos h₀ (ht.2 x hx _ _ hw hc) with e|e
  · exact .inr (.inr e)
  rcases abs_choice c with h₁|h₁
  · exact .inl (h₁.symm.trans e)
  exact .inr (.inl (by linarith only [h₁,e]))

end Soliton
end AncientKRF
end
