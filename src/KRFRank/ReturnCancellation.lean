import KRFRank.ReturnSum

/-! # Cancellation across pairs of critical levels in the same fixed component -/
noncomputable section
namespace AncientKRF.Soliton
open Finset
variable {ι α : Type*} [Fintype α]

def risingCount (a : α → ℝ) (t : ℝ) : ℕ :=
  (univ.filter fun i => 0 < a i ∧ Real.cos (a i*t) = 1).card

def fallingCount (a : α → ℝ) (t : ℝ) : ℕ :=
  (univ.filter fun i => a i < 0 ∧ Real.cos (a i*t) = 1).card

theorem signedReturn_count (a : α → ℝ) (t : ℝ) :
    ∑ i, signedReturn (a i) t = (risingCount a t:ℝ) - (fallingCount a t:ℝ) := by
  have he (i) : signedReturn (a i) t =
      (if 0 < a i ∧ Real.cos (a i*t) = 1 then 1 else 0) -
      (if a i < 0 ∧ Real.cos (a i*t) = 1 then 1 else 0) := by
    unfold signedReturn
    split_ifs with hp hn <;> norm_num
    exact hp.1.not_gt hn.1
  simp only [he,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    risingCount,fallingCount]

open Classical in
theorem return_cancellation (S : Finset ι) (a : ι → α → ℝ) (k : ι → ℕ)
    (h : ∀ t : ℝ, ∃ R : ι → ι → Prop, ∀ x ∈ S,
      risingCount (a x) t = ∑ y ∈ S with R x y, 2*k y ∧
      fallingCount (a x) t = ∑ y ∈ S with R y x, 2*k y) :
    ∑ x ∈ S, (k x:ℝ) * ∑ i, a x i = 0 := by
  have he (t : ℝ) : ∑ x ∈ S, (k x:ℝ) * ∑ i, signedReturn (a x i) t = 0 := by
    obtain ⟨R,hR⟩ := h t
    simp only [signedReturn_count,mul_sub,sum_sub_distrib]
    apply sub_eq_zero.mpr
    let U (x y : ι) : ℝ := if R x y then k x * (2*(k y:ℝ)) else 0
    calc
      _ = ∑ x ∈ S, ∑ y ∈ S, U x y := by
        apply sum_congr rfl
        intro x hx
        rw [(hR x hx).1]
        simp [U,← sum_filter,mul_sum]
      _ = ∑ y ∈ S, ∑ x ∈ S, U x y := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro y hy
        rw [(hR y hy).2]
        simp [U,← sum_filter,mul_sum]
        apply sum_congr rfl
        intro x _
        ring
  rw [show (∑ x ∈ S, (k x:ℝ) * ∑ i, a x i) =
      ∑ p ∈ S ×ˢ (univ : Finset α), (k p.1:ℝ) * a p.1 p.2 by
    simp only [sum_product,mul_sum]]
  apply return_sum (S ×ˢ (univ : Finset α)) (a := fun p => a p.1 p.2) (c := fun p => (k p.1:ℝ))
  intro t
  rw [sum_product]
  simpa only [mul_sum] using he t

end AncientKRF.Soliton
end
