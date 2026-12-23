import KRFRank.TripleDrop

/-! # The initial and final steps along oriented triples -/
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

namespace SixAxis

omit [NeZero n] [ConnectedSpace M] in
theorem maximum (E : SixAxis H P Q σ) (ht : 0 < t) (x : M) :
    σ*t*f x ≤ σ*t*f Q := by
  rw [mul_comm σ t,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (E.range x).2 ht.le

theorem strict (E : SixAxis H P Q σ) (ht : 0 < t) (hx : x ≠ Q) :
    σ*t*f x < σ*t*f Q := by
  rw [mul_comm σ t,mul_assoc,mul_assoc]
  exact mul_lt_mul_of_pos_left (E.gt hx) ht

omit [ConnectedSpace M] in
theorem launch (E : SixAxis H P Q σ) (ht : 0 < t)
    (D : Triple G P (σ*t) (σ*b) (σ*c)) :
    ∃ y, gradFun G f y = 0 ∧ y ≠ P ∧
      P ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) y ∧
      ∃ a' b' c', Triple G y (σ*a') (σ*b') (σ*c') ∧
        WeightDrop t t a' ∧ WeightDrop t b b' ∧ WeightDrop t c c' := by
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank D.first
  obtain ⟨u,d,hu,hd,h₁⟩ := D
  obtain ⟨y,hm,hy,hl,h₂⟩ := h.index_step E.lower hv hw
    (mul_ne_zero E.nonzero ht.ne') hu hd
  rw [E.mag,abs_of_pos ht] at hm
  refine ⟨y,hy,fun he => hl.ne (by rw [he]),fixed_flip (action_fixed h.kahler E.lower _) hm,?_⟩
  exact E.transport ht h₁ fun v' d' hv' hd' => (h₂ v' d' hv' hd').2

theorem arrive (E : SixAxis H P Q σ) (ht : 0 < t) (hx : gradFun G f x = 0)
    (D : Triple G x (σ*t) (σ*b) (σ*c)) (hb : b ≤ t) (hc : c ≤ t) :
    Q ∈ fixedComponent (action h.kahler f (2*Real.pi/t)) x ∧
    ∃ a' b' c', Triple G Q (σ*a') (σ*b') (σ*c') ∧
      WeightDrop t t a' ∧ WeightDrop t b b' ∧ WeightDrop t c c' := by
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank D.first
  obtain ⟨u,d,hu,hd,h₁⟩ := D
  have hm (i) : σ*t*d i ≤ (σ*t)^2 := by
    rw [sq,mul_comm σ t,mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht.le
    rw [mul_comm t σ,E.twice]
    rcases h₁.mem i with he|he|he <;> rw [he,E.twice]
    · exact hb
    exact hc
  obtain ⟨h₂,_,h₃⟩ := H.end_step hx hv hw (mul_ne_zero E.nonzero ht.ne')
    (E.maximum ht) hu hd hm
  rw [E.mag,abs_of_pos ht] at h₂
  exact ⟨h₂,E.transport ht h₁ h₃⟩

theorem weight_bounds (E : SixAxis H P Q σ) (hx : gradFun G f x = 0)
    (ha : 0 < Module.finrank ℝ (weightSpace G x (σ*a))) :
    -r ≤ a ∧ a ≤ r ∧ a ≠ 0 := by
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank ha
  have h₁ := H.bound _ _ _ (unit_nonzero hv) hw
  rw [E.mag,abs_le] at h₁
  refine ⟨h₁.1,h₁.2,fun he => ?_⟩
  rw [he,mul_zero,H.nondegenerate_six E.dim hx] at ha
  exact lt_irrefl _ ha

theorem positive (E : SixAxis H P Q σ) (hx : gradFun G f x = 0)
    (hq : x ≠ Q) (D : Triple G x (σ*a) (σ*b) (σ*c)) :
    0 < a ∨ 0 < b ∨ 0 < c := by
  by_contra! hn
  have hs : WeightSign G x (-σ) := by
    intro w d hw hd
    rw [neg_mul,neg_nonneg]
    rcases D.mem hw hd with e|e|e <;> rw [e,E.twice]
    · exact hn.1
    · exact hn.2.1
    exact hn.2.2
  have hl := hs.global_min h.kahler h.positive h.soliton (neg_ne_zero.mpr E.nonzero) hx Q
  rw [neg_mul,neg_mul,neg_le_neg_iff] at hl
  exact (E.gt hq).not_ge hl

theorem width (E : SixAxis H P Q σ) (hx : gradFun G f x = 0)
    (hp : x ≠ P) (hq : x ≠ Q)
    (ha : 0 < Module.finrank ℝ (weightSpace G x (σ*a)))
    (hb : 0 < Module.finrank ℝ (weightSpace G x (σ*b))) : a-b ≤ r := by
  obtain ⟨h₁,h₂⟩ := E.interior hp hq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h₃,hm,_⟩ := H.saddle_ranks hx h₁ h₂
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank ha
  obtain ⟨w,hu,ht⟩ := unit_of_weight_rank hb
  obtain ⟨hl,hu'⟩ := hm _ _ (unit_nonzero hv) hw
  obtain ⟨hd,hc⟩ := hm _ _ (unit_nonzero hu) ht
  rcases E.sign with e|e <;> rw [e] at hl hu' hd hc <;> linarith only [hl,hu',hd,hc,h₃]

end SixAxis


end Soliton
end AncientKRF
end
