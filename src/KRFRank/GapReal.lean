import KRFRank.GapExcess

/-! # The integer comparisons contradict the mass inequality -/
noncomputable section
namespace AncientKRF.Soliton
set_option maxHeartbeats 900000

theorem gap_real {m u v : ℕ} (hm : m = u+v) (hu : 2 ≤ u) (hv : 2 ≤ v) (hl : m ≤ 131) :
    (m.factorial:ℝ)*((m:ℝ)+1)*Real.exp (m+1:ℝ) <
      ((m:ℝ)+4)*(((m:ℝ)+v+1)^u * ((m:ℝ)+u+1)^v + ((m:ℝ)+1)^m) := by
  have h := gapExcess_of_le (by omega) hl
  unfold gapExcess at h
  have hn := h.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (gapProduct.lower hm hu hv) _)))
  unfold gapProduct at hn
  have he : (m.factorial:ℝ)*(m+1:ℝ)*(27182818286:ℝ)^(m+1) <
      ((m:ℝ)+4)*(((m:ℝ)+v+1)^u * ((m:ℝ)+u+1)^v + ((m:ℝ)+1)^m)*
      (10000000000:ℝ)^(m+1) := by exact_mod_cast hn
  have hh : Real.exp (m+1:ℝ) ≤ ((27182818286:ℝ)/10000000000)^(m+1) := by
    rw [show (m+1:ℝ) = ((m+1:ℕ):ℝ)*1 by simp,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
  rw [div_pow,← mul_div_assoc]
  exact (div_lt_iff₀ (by positivity)).mpr he

end AncientKRF.Soliton
end
