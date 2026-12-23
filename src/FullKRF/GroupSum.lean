import FullKRF.GroupExpansion

/-! # Approximating a small sum by one displacement -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Conjugacy
set_option maxHeartbeats 850000

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Expansion
variable (p : Expansion G V) {r ε : ℝ}


theorem merge {ι : Type*} (h : ∀ x y, ‖p.D y‖ ≤ r →
    ‖p.D (x*y) - (p.D x + p.D y)‖ ≤ ε * ‖p.D x‖)
    (f : ι → G) (s : Finset ι) (hs : ∑ i ∈ s, ‖p.D (f i)‖ ≤ r) :
    ∃ b : G, ‖p.D b‖ ≤ ∑ i ∈ s, ‖p.D (f i)‖ ∧
      ‖p.D b - ∑ i ∈ s, p.D (f i)‖ ≤ ε * ∑ i ∈ s, ‖p.D (f i)‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp [p.one],by simp [p.one]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hs
    have hs' := (le_add_of_nonneg_left (norm_nonneg _)).trans hs
    obtain ⟨b,hb,he⟩ := ih hs'
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    refine ⟨f i * b,(p.triangle _ _).trans (add_le_add le_rfl hb),?_⟩
    have hx := h (f i) b (hb.trans hs')
    refine (norm_sub_le_norm_sub_add_norm_sub _ (p.D (f i) + p.D b) _).trans ?_
    rw [add_sub_add_left_eq_sub,mul_add]
    exact add_le_add hx he

end Expansion

end Conjugacy

end Paper
end AncientKRF
end
