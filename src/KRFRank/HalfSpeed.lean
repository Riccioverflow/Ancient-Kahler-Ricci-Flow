import KRFRank.NoMiddlePair

/-! # The two lower endpoint speeds must lie on the same side of half the maximum -/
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
variable {D : SixSpectrum H P Q σ a b c d}

theorem OneWay.separate {E : SixAxis H P Q σ} (W : OneWay E x t) :
    P ∉ fixedComponent (action h.kahler f (2*Real.pi/t)) Q := by
  intro hm
  have h₁ : P ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) x := by
    unfold fixedComponent
    rwa [connectedComponentIn_eq W.fixed]
  exact (E.lt W.ne).not_ge (W.sign.bound h E.nonzero W.critical h₁)

theorem SixSpectrum.cross_ratio (D : SixSpectrum H P Q σ a b c d)
    (he : a = c) (hm : P ∈ fixedComponent (action h.kahler f (2*Real.pi/b)) Q) :
    b = 2*a := by
  have hb := D.bounds.1
  have ha := D.left
  have h₁ := (angle_at_period hb (.inr (abs_of_pos hb))).1
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank D.last.swap.first
  obtain ⟨s,w,hw',hs,ht⟩ := hw.match_component hv h.positive h.soliton D.axis.upper D.axis.lower hm
  have hc : Real.cos ((2*a)*(2*Real.pi/b)) = 1 := by
    rcases D.first.mem (unit_nonzero hw') hs with e|e|e
    · rw [e,show σ*b - -σ*c = σ*(-a-b)*(-1) by rw [he]; ring,
        mul_neg_one,neg_mul,Real.cos_neg,D.axis.angle,cos_turn_diff h₁,neg_mul,Real.cos_neg] at ht
      have h₂ := speed_bound hb ha.ne' ht
      rw [abs_of_pos ha] at h₂
      exact (D.mid.not_ge h₂).elim
    · rwa [e,show σ*a - -σ*c = σ*(2*a) by rw [he]; ring,D.axis.angle] at ht
    rw [e,show σ*r - -σ*c = -(σ*(-(2*a)-b)) by rw [← D.inner,he]; ring,
        neg_mul,Real.cos_neg,D.axis.angle,cos_turn_diff h₁,neg_mul,Real.cos_neg] at ht
    exact ht
  have hp : 0 < 2*a := by positivity
  have hl : |2*a| < 2*b := by rw [abs_of_pos hp]; linarith only [D.mid]
  exact ((abs_of_pos hp).symm.trans ((small_turn hb hl hc).resolve_left hp.ne')).symm

theorem SixSpectrum.cross_period (D : SixSpectrum H P Q σ a b c d)
    (he : a = c) (hm : P ∈ fixedComponent (action h.kahler f (2*Real.pi/b)) Q) :
    CriticalPeriod G f a ∧ Real.cos (r*(2*Real.pi/a)) = 1 := by
  have hb := D.cross_ratio he hm
  have h₁ := (angle_at_period D.left (.inr (abs_of_pos D.left))).1
  have h₂ : Real.cos (b*(2*Real.pi/a)) = 1 := by rw [hb]; exact double_turn D.left
  have h₃ : Real.cos (r*(2*Real.pi/a)) = 1 := by
    rw [← cos_turn_diff (s := r) h₁,show r-a = b by linarith only [D.inner,he],h₂]
  refine ⟨h.full_period D.axis.lower D.left ?_,h₃⟩
  intro v s hv hs
  rcases D.first.mem hv hs with e|e|e <;> rw [e,D.axis.angle]
  · exact h₂
  · exact h₁
  exact h₃

variable [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem SixAxis.symmetric_bound (E : SixAxis H P Q σ) (hx : gradFun G f x = 0)
    (hp : x ≠ P) (hq : x ≠ Q) (X : SymmetricSaddle G x t) : 2*t ≤ r := by
  have hl := X.plus
  have hu := X.minus
  have h₁ : 0 < Module.finrank ℝ (weightSpace G x (σ*t)) := by
    rcases E.sign with e|e
    · rw [e,one_mul]
      exact (by decide : 0 < 2).trans_le hl
    rw [e,neg_one_mul]
    exact (by decide : 0 < 2).trans_le hu
  have h₂ : 0 < Module.finrank ℝ (weightSpace G x (σ*(-t))) := by
    rcases E.sign with e|e
    · rw [e,one_mul]
      exact (by decide : 0 < 2).trans_le hu
    rw [e,neg_one_mul,neg_neg]
    exact (by decide : 0 < 2).trans_le hl
  linarith only [E.width hx hp hq h₁ h₂]

theorem SixSpectrum.no_cross (D : SixSpectrum H P Q σ a b c d)
    (he : a = c) (hm : P ∈ fixedComponent (action h.kahler f (2*Real.pi/b)) Q) : False := by
  have hb := D.cross_ratio he hm
  have hd : d = b := by linarith only [D.outer,D.inner,he]
  obtain ⟨ht,hr⟩ := D.cross_period he hm
  apply D.axis.uncancelled
  · rw [D.first.value h D.axis.dim D.axis.lower,D.last.value h D.axis.dim D.axis.upper,hd,he]
    ring
  · rw [D.first.product,D.last.product,hd,he]
    ring
  intro x hx hp hq
  rcases D.axis.saddles hx hp hq with ⟨t,X⟩|⟨t,X⟩|⟨t,X⟩
  · have h₁ := D.axis.symmetric_bound hx hp hq X
    have h₂ : |t| < 2*a := by rw [abs_of_pos X.pos]; linarith only [hb,he,h₁,D.inner,D.left]
    have h₃ := X.plus
    have h₄ := ht.turn hx (by omega : 0 < Module.finrank ℝ (weightSpace G x t))
    have heq := (abs_of_pos X.pos).symm.trans
      ((small_turn D.left h₂ h₄).resolve_left X.pos.ne')
    subst t
    exact ⟨a,X,ht⟩
  · rcases X.candidates (D := D) with e|e
    · exact (X.side.avoid (by rwa [e,← he])).elim
    exact (X.side.separate (by rwa [e,hd])).elim
  rcases X.candidates (D := D.reverse) with e|e
  · exact (X.side.avoid (by rwa [e])).elim
  exact (X.side.separate (by rw [e]; exact fixed_flip (action_fixed h.kahler D.axis.upper _) hm)).elim

theorem SixSpectrum.from_large (D : SixSpectrum H P Q σ a b c d) (hl : c < b) :
    ∃ x, MiddleTriple D x := by
  rcases D.large hl with ⟨he,hm⟩|h
  · exact (D.no_cross he hm).elim
  exact h

theorem SixSpectrum.one_small (D : SixSpectrum H P Q σ a b c d) : b ≤ c ∨ d ≤ a := by
  by_contra! hn
  obtain ⟨x,X⟩ := D.from_large hn.1
  obtain ⟨y,Y⟩ := D.reverse.from_large hn.2
  exact X.no_both Y


end Soliton
end AncientKRF
end
