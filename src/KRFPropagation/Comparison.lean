import KRFPropagation.Join

/-! # Scale-independent perturbation of the far endpoint -/
noncomputable section
open Set
namespace AncientKRF.Reduced

/-- The coefficient tends to one even at the terminal pole. -/
def factor (K δ : ℝ) := (1+δ)*(Real.exp (8*K^2*δ))^2

theorem factor_ge {K δ : ℝ} (hd : 0 ≤ δ) : 1 ≤ factor K δ := by
  have he := Real.one_le_exp (show 0 ≤ 8*K^2*δ by positivity)
  exact one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1+δ)
    (one_le_pow₀ he)

theorem move_energy {s a δ x y r K A : ℝ} (hs : 0 < s) (ha : a < s) (hd : 0 < δ)
    (hd' : δ ≤ 1) (eq : s-a = δ*s)
    (hx : x^2 ≤ (s-a)*(2*A)) (hy : y ≤ δ^2*s) (hy' : 0 ≤ y)
    (hr : r ≤ Real.exp (8*K^2*δ)*x + y) (hr' : 0 ≤ r) :
    r^2/(2*(s-a)) ≤ factor K δ*A + δ*s := by
  let e := Real.exp (8*K^2*δ)
  have hcross : (e*x+y)^2 ≤ (1+δ)*(e*x)^2+(1+δ)*y^2/δ := by
    apply (sub_le_iff_le_add').mp
    rw [le_div_iff₀ hd]
    linarith only [sq_nonneg (δ*(e*x)-y)]
  have hold : (1+δ)*(e*x)^2 ≤ factor K δ*A*(2*(s-a)) := by
    rw [mul_pow]
    unfold factor
    have h0 := mul_le_mul_of_nonneg_left hx (show 0 ≤ (1+δ)*e^2 by positivity)
    unfold e at h0 ⊢
    linarith only [h0]
  have hnew : (1+δ)*y^2/δ ≤ δ*s*(2*(s-a)) := by
    rw [div_le_iff₀ hd,eq]
    calc
      _ ≤ 2*(δ^2*s)^2 := mul_le_mul (by linarith only [hd']) (pow_le_pow_left₀ hy' hy 2)
          (sq_nonneg _) (by norm_num)
      _ = δ*(δ*s*(2*(δ*s))*δ) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hd'
  rw [div_le_iff₀ (by linarith only [ha] : 0 < 2*(s-a)),add_mul]
  exact (pow_le_pow_left₀ hr' hr 2).trans (hcross.trans (add_le_add hold hnew))

theorem split_end {s δ : ℝ} (hs : 0 < s) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    s/2 ≤ s-δ*s ∧ s-δ*s < s := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hd' hs.le]
  · exact sub_lt_self _ (mul_pos hd hs)

end AncientKRF.Reduced
