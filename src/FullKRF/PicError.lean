import FullKRF.PicSum

/-! # Perturbing the mixed term by a real space form -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

theorem mult_error {a b c d : ℂ} {δ L : ℝ}
    (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L) (hc : ‖c‖ ≤ 2) (hd : ‖d‖ ≤ 2)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    |((a + δ*c)*(b + δ*d)).re - (a*b).re| ≤ δ * (4*L+4) := by
  rw [← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  rw [show (a + δ*c)*(b + δ*d)-a*b = δ * ((a*d+c*b) + δ*(c*d)) by ring]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
  apply mul_le_mul_of_nonneg_left _ hδ
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
  have hL := (norm_nonneg _).trans ha
  have h₁ := mul_le_mul ha hd (norm_nonneg _) hL
  have h₂ := mul_le_mul hc hb (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  have h₃ := mul_le_mul hδ' (mul_le_mul hc hd (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) zero_le_one
  linarith only [h₁,h₂,h₃]

variable [DecidableEq ι]

theorem mass_unit (i : ι) : mass (unit i) = 1 := by
  rw [mass,unit_real,unit,single_one_dotProduct,Pi.single_eq_same,Complex.one_re]

theorem space_bound {z w : Vec ι} (hz : mass z = 1) (hw : mass w = 1)
    (i j : ι) : ‖(space ι).eval (star z) (unit i) w (unit j)‖ ≤ 2 := by
  have hu : mass (star z) = 1 := by rw [mass_star,hz]
  unfold space
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h₁ := mul_le_mul (dot_le hu hw) (dot_le (mass_unit i) (mass_unit j)) (norm_nonneg _) zero_le_one
  have h₂ := mul_le_mul (dot_le hu (mass_unit j)) (dot_le (mass_unit i) hw) (norm_nonneg _) zero_le_one
  linarith only [h₁,h₂]

namespace Form

def Bound (R : Form ι) (L : ℝ) := ∀ z w : Vec ι, mass z = 1 → mass w = 1 →
  ∀ i j : ι, ‖R.eval (star z) (unit i) w (unit j)‖ ≤ L

theorem sharp_error {R : Form ι} {δ L : ℝ} {z w : Vec ι}
    (hr : R.Bound L) (hz : mass z = 1) (hw : mass w = 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    sharp ((R.shift δ).gram z w) - sharp (R.gram z w) ≤
      (Fintype.card ι : ℝ)^2 * (2 * (δ * (4*L+4))) := by
  unfold sharp
  simp only [← Finset.sum_sub_distrib]
  have he : (Fintype.card ι : ℝ)^2 * (2 * (δ * (4*L+4))) =
      ∑ _i : ι, ∑ _j : ι, 2 * (δ * (4*L+4)) := by simp; ring
  rw [he]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [gram,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
    of_apply,shift,Complex.sub_re]
  have h₁ := (abs_le.mp (mult_error (hr z z hz hz i j) (hr w w hw hw i j)
    (space_bound hz hz i j) (space_bound hw hw i j) hδ hδ')).2
  have h₂ := (abs_le.mp (mult_error (hr z w hz hw i j) (hr w z hw hz i j)
    (space_bound hz hw i j) (space_bound hw hz i j) hδ hδ')).1
  change _ ≤ _
  linarith only [h₁,h₂]

end Form

end AncientKRF.Paper.Isotropic
end
