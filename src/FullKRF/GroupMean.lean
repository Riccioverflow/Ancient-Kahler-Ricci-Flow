import FullKRF.GroupFraction
import FullKRF.GroupSum

/-! # Rounding the mean of small displacements inside the group -/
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


theorem approximate_mean (ι : Type*) [Fintype ι] [Nonempty ι] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℝ, M ≤ δ → ∀ f : ι → G, (∀ i, ‖p.D (f i)‖ ≤ M) →
      ∃ b, ‖p.D b - (Fintype.card ι : ℝ)⁻¹ • ∑ i, p.D (f i)‖ ≤ M / 4 := by
  let n : ℝ := Fintype.card ι
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  have hn' : 0 < n := zero_lt_one.trans_le hn
  let ε := 1 / (36*n)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε * n = 1 / 36 := by unfold ε; field_simp
  obtain ⟨r,hr,hp⟩ := p.error ε hε
  obtain ⟨s,hs,hq⟩ := p.shorten hε
  refine ⟨min r s / n,by positivity,?_⟩
  intro M hM f hf
  let B := ∑ i, ‖p.D (f i)‖
  have hB : B ≤ n*M := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)).trans_eq
    (by simp [n])
  have h₀ : B ≤ min r s := hB.trans (by rw [mul_comm]; exact (le_div_iff₀ hn').mp hM)
  obtain ⟨b,hb,hb'⟩ := p.merge hp f Finset.univ (h₀.trans (min_le_left _ _))
  have hi : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  obtain ⟨c,hc⟩ := hq b (hb.trans (h₀.trans (min_le_right _ _))) n⁻¹ (by positivity) hi
  refine ⟨c,(norm_sub_le_norm_sub_add_norm_sub _ (n⁻¹ • p.D b) _).trans ?_⟩
  change _ + ‖n⁻¹ • p.D b - n⁻¹ • ∑ i, p.D (f i)‖ ≤ _
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn')]
  have h₁ := mul_le_of_le_one_left (norm_nonneg (p.D b - ∑ i, p.D (f i))) hi
  have h₂ := mul_le_mul_of_nonneg_left (hb.trans hB) hε.le
  have h₃ := mul_le_mul_of_nonneg_left hB hε.le
  unfold B at h₂ h₃
  linarith only [h₁,h₂,h₃,hc,hb',congrArg (fun x => x * M) he]

end Expansion

end Conjugacy

end Paper
end AncientKRF
end
