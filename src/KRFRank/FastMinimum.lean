import KRFRank.UniqueFixedMinimum

/-! # Opposite speeds on a fixed component with one moving complex line -/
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

variable {c : ℝ} {w z : M}

theorem RankFourPoint.fast_min (D : RankFourPoint H x a b) (ht : a < |c|) (ht' : -b < |c|)
    (hy : gradFun G f y = 0) (hc : 0 < Module.finrank ℝ (weightSpace G y c)) :
    Module.finrank ℝ (weightSpace G y 0) = 0 ∧ Module.finrank ℝ (weightSpace G y c) = 2 ∧
    ReturnSign G y (2*Real.pi/|c|) c ∧
    ∀ z ∈ fixedComponent (action h.kahler f (2*Real.pi/|c|)) y, z ≠ y → c*f y < c*f z := by
  have hpos := D.pos.trans ht
  have hn := abs_pos.mp hpos
  obtain ⟨hz,hr,hu⟩ := D.one_return ht ht' hy hc hn (angle_at_period hpos (.inr rfl)).1
  have hs : ReturnSign G y (2*Real.pi/|c|) c := by
    intro v d hv hd hr'
    rcases hu v d hv hd hr' with e|e
    · rw [e,mul_zero]
    rw [e]
    exact mul_self_nonneg _
  exact ⟨hz,hr,hs,fun _ hm hne =>
    lt_of_not_ge fun hh => hne (hs.unique_minimum h hn hy hm hh hz)⟩

theorem RankFourPoint.opposite_fast (D : RankFourPoint H x a b)
    (ht : a < |c|) (ht' : -b < |c|)
    (hy : gradFun G f y = 0) (hc : 0 < Module.finrank ℝ (weightSpace G y c))
    (hz : gradFun G f z = 0) (hm : z ∈ fixedComponent (action h.kahler f (2*Real.pi/|c|)) y)
    (hne : z ≠ y) :
    c*f y < c*f z ∧ Module.finrank ℝ (weightSpace G z (-c)) = 2 ∧
    Module.finrank ℝ (weightSpace G z 0) = 0 := by
  obtain ⟨_,_,_,hh⟩ := D.fast_min ht ht' hy hc
  have hl := hh z hm hne
  have hpos := D.pos.trans ht
  have hn := abs_pos.mp hpos
  obtain ⟨v,d,_,hv,hd,hd',hle,hret,_⟩ := h.fixed_step hpos hz
    (fixed_flip (action_fixed h.kahler hy _) hm) (σ := -c)
    (by rw [neg_mul,neg_mul]; exact neg_lt_neg hl)
  rw [neg_mul,neg_pos] at hd'
  have hu : |d| ≤ |c| := by
    have hdn := right_ne_zero_of_mul hd'.ne
    obtain ⟨w,hw,hw',hl',_⟩ := h.strict_gap hz hv hd hdn
    obtain ⟨u,e,_,hu,he,he',hde,hre,_⟩ := h.fixed_step (abs_pos.mpr hdn) hw'
      (fixed_flip (action_fixed h.kahler hz _) hw) (σ := -d)
      (by rw [neg_mul,neg_mul]; exact neg_lt_neg hl')
    rw [neg_mul,neg_pos] at he'
    have hec : 0 < c*e := by
      apply pos_of_mul_pos_right _ (sq_nonneg d)
      convert mul_pos_of_neg_of_neg hd' he' using 1
      ring
    have hr := lift_turn hpos hdn hret hre
    have hw₀ : w ∈ fixedComponent (action h.kahler f (2*Real.pi/|c|)) y := by
      unfold fixedComponent
      rw [connectedComponentIn_eq hm]
      exact h.fixed_lift hz hpos hdn hret hw
    have hne' := right_ne_zero_of_mul hec.ne'
    obtain ⟨_,_,ho⟩ := D.one_return ht ht' hw' (weight_rank_pos hu he) hne' hr
    have hw₁ : ReturnSign G w (2*Real.pi/|c|) c := by
      intro v' k hv' hk hk'
      rcases ho _ _ hv' hk hk' with heq|heq
      · rw [heq,mul_zero]
      exact heq.symm ▸ hec.le
    have hw₂ := hw₁.bound h hn hw' (fixed_flip (action_fixed h.kahler hy _) hw₀)
    have hw₃ : w = y := Classical.byContradiction fun hw₃ => (hh w hw₀ hw₃).not_ge hw₂
    subst w
    obtain ⟨_,_,ho'⟩ := D.one_return ht ht' hy hc hn (angle_at_period hpos (.inr rfl)).1
    rwa [← (ho' _ _ (unit_nonzero hu) he hr).resolve_left hne']
  have heq : d = -c := by
    rcases hn.lt_or_gt with h₀|h₀
    · have hd₀ := pos_of_mul_neg_right hd' h₀.le
      rw [abs_of_neg h₀,abs_of_pos hd₀] at hu hle
      exact le_antisymm hu hle
    have hd₀ := neg_of_mul_neg_right hd' h₀.le
    rw [abs_of_pos h₀,abs_of_neg hd₀] at hu hle
    linarith only [hu,hle]
  obtain ⟨h₀,h₁,_⟩ := D.one_return ht ht' hz (weight_rank_pos hv hd)
    (right_ne_zero_of_mul hd'.ne) hret
  exact ⟨hl,by rwa [← heq],h₀⟩


end Soliton
end AncientKRF
end
