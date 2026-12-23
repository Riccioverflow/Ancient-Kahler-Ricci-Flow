import FullKRF.GroupAlignment

/-! # Uniformly approximating scalar multiples of a small displacement -/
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


theorem shorten (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : G, ‖p.D a‖ ≤ δ → ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      ∃ b : G, ‖p.D b - c • p.D a‖ ≤ 8*ε*‖p.D a‖ := by
  by_contra! hn
  choose a ha c hc hc' h using fun i : ℕ => hn (1 / ((i:ℝ)+1)) (by positivity)
  have hp (i) : 0 < ‖p.D (a i)‖ := by
    apply norm_pos_iff.mpr
    intro he
    have h₀ := h i 1
    simp [he,p.one] at h₀
  have ht : Tendsto (fun i => ‖p.D (a i)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) ha tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨R,hR,he⟩ := p.error ε hε
  obtain ⟨i,j,hi,hj,hij⟩ := p.align hε hp ht hR
  let t := c i * ‖p.D (a i)‖
  have ht₀ : 0 ≤ t := mul_nonneg (hc i) (norm_nonneg _)
  have ht₁ : t ≤ ‖p.D (a i)‖ := mul_le_of_le_one_left (norm_nonneg _) (hc' i)
  obtain ⟨b,hb⟩ := p.walk hε he (hp j) ht₀ (ht₁.trans hi)
  apply (h i b).not_ge
  have hs : t • p.direction (a i) = c i • p.D (a i) := by
    rw [show t = c i * ‖p.D (a i)‖ from rfl,mul_smul,p.scale_direction (hp i)]
  rw [← hs]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (t • p.direction (a j)) _).trans ?_
  rw [norm_sub_rev (t • p.direction (a j)) (t • p.direction (a i)),← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg ht₀]
  linarith only [hb,hj,mul_le_mul_of_nonneg_left ht₁ hε.le,
    mul_le_mul_of_nonneg_left hij ht₀]

end Expansion

end Conjugacy

end Paper
end AncientKRF
end
