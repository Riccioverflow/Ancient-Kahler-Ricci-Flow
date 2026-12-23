import KRFRank.WeightPeriod

/-! # Recovering the signed sum of weights from the numbers returning at each time -/
noncomputable section
namespace AncientKRF.Soliton
open Finset

def signedReturn (a t : ℝ) : ℝ :=
  if 0 < a ∧ Real.cos (a*t) = 1 then 1
  else if a < 0 ∧ Real.cos (a*t) = 1 then -1 else 0

theorem signedReturn_eq (a t : ℝ) :
    signedReturn a t = if Real.cos (|a| * t) = 1 then Real.sign a else 0 := by
  rcases lt_trichotomy a 0 with hn|hn|hn
  · simp [signedReturn,hn,hn.not_gt,abs_of_neg hn,neg_mul,Real.cos_neg,Real.sign_of_neg]
  · simp [hn,signedReturn]
  simp [signedReturn,hn,hn.not_gt,abs_of_pos hn,Real.sign_of_pos]

theorem return_sum {ι : Type*} (s : Finset ι) (a c : ι → ℝ)
    (h : ∀ t, ∑ i ∈ s, c i * signedReturn (a i) t = 0) :
    ∑ i ∈ s, c i * a i = 0 := by
  classical
  let R := fun i => |a i|
  let S := s.image R
  let b := fun r => ∑ i ∈ s with R i = r, c i * Real.sign (a i)
  have hb (t : ℝ) : ∑ r ∈ S, (if Real.cos (r*t) = 1 then b r else 0) = 0 := by
    refine Eq.trans ?_ (h t)
    rw [← sum_fiberwise_of_maps_to (g := R) (t := S)
      (fun i hi => mem_image_of_mem R hi)]
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : Real.cos (r*t) = 1
    · rw [ite_eq_left hr]
      apply sum_congr rfl
      intro i hi
      rw [signedReturn_eq,show |a i| = r from (mem_filter.mp hi).2,ite_eq_left hr]
    rw [ite_eq_right hr]
    symm
    apply sum_eq_zero
    intro i hi
    rw [signedReturn_eq,show |a i| = r from (mem_filter.mp hi).2,ite_eq_right hr,mul_zero]
  have hz (r : ℝ) (hr : r ∈ S) : b r = 0 := by
    by_contra hne
    let T := S.filter fun r => b r ≠ 0
    let m := T.max' ⟨r,mem_filter.mpr ⟨hr,hne⟩⟩
    obtain ⟨hm,hn⟩ := mem_filter.mp (show m ∈ T from max'_mem _ _)
    have h0 : b 0 = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have ha := abs_eq_zero.mp (show |a i| = 0 from (mem_filter.mp hi).2)
      simp [ha]
    have hp : 0 < m := by
      obtain ⟨i,_,hi⟩ := mem_image.mp hm
      exact lt_of_le_of_ne ((abs_nonneg (a i)).trans_eq hi) (fun e => hn (e ▸ h0))
    have he := hb (2*Real.pi/m)
    rw [sum_eq_single_of_mem m hm] at he
    · rw [mul_div_cancel₀ _ hp.ne',Real.cos_two_pi,ite_eq_left rfl] at he
      exact hn he
    intro y hy hym
    split
    · next hcos =>
      by_contra hny
      have hle : y ≤ m := le_max' T y (mem_filter.mpr ⟨hy,hny⟩)
      have hge := speed_bound hp (show y ≠ 0 by rintro rfl; exact hny h0) hcos
      obtain ⟨i,_,hi⟩ := mem_image.mp hy
      rw [abs_of_nonneg (show 0 ≤ y from (abs_nonneg (a i)).trans_eq hi)] at hge
      exact hym (hle.antisymm hge)
    rfl
  rw [← sum_fiberwise_of_maps_to (g := R) (t := S) (fun i hi => mem_image_of_mem R hi)]
  apply sum_eq_zero
  intro r hr
  rw [← zero_mul r,← hz r hr]
  unfold b
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_assoc,← show |a i| = r from (mem_filter.mp hi).2]
  rcases lt_trichotomy (a i) 0 with ha|ha|ha
  · rw [Real.sign_of_neg ha,abs_of_neg ha,neg_one_mul,neg_neg]
  · simp [ha]
  rw [Real.sign_of_pos ha,abs_of_pos ha,one_mul]

end AncientKRF.Soliton
end
