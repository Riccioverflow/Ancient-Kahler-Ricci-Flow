import KRFRank.SymmetricSaddle

/-! # Dominant weights and their opposite at the extremum -/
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

structure DominantWeight (G : SmoothRiemannianMetric I₁ M) (x : M) (a : ℝ) : Prop where
  ne : a ≠ 0
  rank : 2 ≤ Module.finrank ℝ (weightSpace G x a)
  bound : ∀ v c, v ≠ 0 → Weight G x v c → |c| ≤ |a|
  opposite : ∀ v, v ≠ 0 → ¬ Weight G x v (-a)

theorem FastSlice.saddle_cases (H : FastSlice h p q r) (hx : gradFun G f x = 0)
    (hp : f p < f x) (hq : f x < f q) :
    (∃ t, SymmetricSaddle G x t) ∨ ∃ s, DominantWeight G x s ∧ |s| < r := by
  obtain ⟨a,b,_,_,_,_,_,_,ha,hb,hw,hh,_,_,h₁,h₂⟩ := H.saddle_ranks hx hp hq
  rcases lt_trichotomy a (-b) with hl|hl|hl
  · right
    refine ⟨b,⟨hb.ne,by omega,?_,?_⟩,by rw [abs_of_neg hb]; linarith only [ha,hw]⟩
    · intro v c hv hc
      obtain ⟨h₃,h₄⟩ := hh _ _ hv hc
      rw [abs_of_neg hb,abs_le]
      exact ⟨by simpa using h₃, h₄.trans hl.le⟩
    exact fun v hv hc => hl.not_ge (hh _ _ hv hc).2
  · left
    have he : b = -a := by linarith only [hl]
    refine ⟨a,ha,by omega,by rw [← he]; omega,?_⟩
    intro v c hv hc
    obtain ⟨h₃,h₄⟩ := hh _ _ hv hc
    exact abs_le.mpr ⟨by rwa [← he],h₄⟩
  right
  refine ⟨a,⟨ha.ne',by omega,?_,?_⟩,by rw [abs_of_pos ha]; linarith only [hb,hw]⟩
  · intro v c hv hc
    obtain ⟨h₃,h₄⟩ := hh _ _ hv hc
    rw [abs_of_pos ha,abs_le]
    exact ⟨by linarith only [h₃,hl],h₄⟩
  intro v hv hc
  linarith only [hl,(hh _ _ hv hc).1]

omit [CompactSpace M] [ConnectedSpace M] [NeZero n] in
theorem DominantWeight.sign (D : DominantWeight G x a) :
    ReturnSign G x (2*Real.pi/|a|) a := by
  intro v c hv hc ht
  have hp := abs_pos.mpr D.ne
  rcases small_turn hp ((D.bound _ _ hv hc).trans_lt (by linarith only [hp])) ht with e|e
  · rw [e,mul_zero]
  rcases abs_eq_abs.mp e with h|h
  · rw [h]
    exact mul_self_nonneg _
  exact (D.opposite v hv (by rwa [← h])).elim

variable {z : M}

theorem DominantWeight.link (D : DominantWeight G x a) (H : FastSlice h p q r)
    (hx : gradFun G f x = 0) (hz : gradFun G f z = 0) (hl : a*f x < a*f z)
    (he : ∀ y, a*f y ≤ a*f z) :
    z ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x ∧
    0 < Module.finrank ℝ (weightSpace G z (-a)) := by
  obtain ⟨e,c,hu,hc⟩ := weight_basis h.kahler h.positive x
  have hm (i) : a*c i ≤ a^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,← sq_abs,sq]
    exact mul_le_mul_of_nonneg_left (D.bound _ _ (e.ne_zero i) (hc i)) (abs_nonneg _)
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank ((by decide : 0 < 2).trans_le D.rank)
  have h₀ := (H.end_step hx hv hw D.ne he hu hc hm).1
  have hp := abs_pos.mpr D.ne
  obtain ⟨w,b,_,hw,hb,hb',hle,hret,_⟩ := h.fixed_step hp hz
    (fixed_flip (action_fixed h.kahler hx _) h₀) (σ := -a)
    (by rw [neg_mul,neg_mul]; exact neg_lt_neg hl)
  rw [neg_mul,neg_pos] at hb'
  have hu' := D.sign.speed_ceiling h hp hx hz h₀ hl
    (fun u s h₁ h₂ _ => D.bound _ _ h₁ h₂) (unit_nonzero hw) hb hb' hret
  rcases abs_eq_abs.mp (le_antisymm hu' hle) with e|e
  · rw [e] at hb'
    exact ((mul_self_nonneg _).not_gt hb').elim
  exact ⟨h₀,by rw [← e]; exact weight_rank_pos hw hb⟩


end Soliton
end AncientKRF
end
