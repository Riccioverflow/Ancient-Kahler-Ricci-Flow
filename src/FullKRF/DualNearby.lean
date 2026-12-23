import FullKRF.DualEstimate

/-! # Uniform contact estimate for a smooth inward vector field -/
noncomputable section
open Set Filter Topology
namespace AncientKRF
namespace Paper
set_option maxHeartbeats 520000
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => X →L[ℝ] ℝ

namespace DualSlice
variable {L : Set (X →L[ℝ] ℝ)} {S T : X} {p : X →L[ℝ] ℝ}

theorem UnitPoint.estimate [FiniteDimensional ℝ X] (h : UnitPoint L S)
    {F : X → X} (hf : ContDiff ℝ 1 F) (hi : Inward L S F) {M : ℝ} (hm : 0 ≤ M) :
    ∃ C : ℝ, ∀ T : X, cone L T → ‖T‖ ≤ M → ∀ p ∈ base L S, ∀ r : ℝ, p T ≤ r → r ≤ 1 →
      ∀ U : X, ‖U‖ ≤ M → (∀ q ∈ base L S, p (T - r • U) ≤ q (T - r • U)) →
      -p (F T) ≤ C*r := by
  let : ProperSpace X := FiniteDimensional.proper ℝ _
  obtain ⟨b,hb⟩ := h.bound
  let B := max b 0
  have hB : 0 ≤ B := le_max_right _ _
  let A := M + (1+B*M)*‖S‖
  have hA : 0 ≤ A := by unfold A; positivity
  let W := Metric.closedBall (0:X) (M+A)
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:X) (M+A)) (isCompact_closedBall _ _)
  refine ⟨B * (K : ℝ) * A,fun T ht hT p hp r hr hr' U hu hl => ?_⟩
  let Y := T - r • U - p (T - r • U) • S
  have hpb : ‖p‖ ≤ B := (hb p hp).trans (le_max_left _ _)
  have hd : ‖T - Y‖ ≤ A*r := lower_distance hpb (hp.2 _ ht) hr hu
  have h₁ : T ∈ W := by
    unfold W
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hT.trans (le_add_of_nonneg_right hA)
  have h₂ : Y ∈ W := by
    have hY := norm_sub_le T (T-Y)
    rw [sub_sub_cancel] at hY
    unfold W
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hY.trans (add_le_add hT (hd.trans (mul_le_of_le_one_right hA hr')))
  obtain ⟨hy,hz⟩ := h.support hp hl
  exact inward_at_nearby hK h₁ h₂ hpb hd (hi Y hy p hp hz)

end DualSlice

end Paper
end AncientKRF
end
