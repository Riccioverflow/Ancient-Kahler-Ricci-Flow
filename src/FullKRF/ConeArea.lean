import FullKRF.ConeWeight

/-! # Expansion of the Kulkarni–Nomizu product on complex bivectors -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Pinching
variable (h k : ι → ℝ) (z w : Vec ι)

theorem double_diag (a b c d : Vec ι) :
    diag h a b * diag k c d =
    ∑ i, ∑ j, (h i : ℂ) * a i * b i * ((k j : ℂ) * c j * d j) := by
  simp only [diag,act,dotProduct,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem kn_diag (a b c d : Vec ι) :
    kn (diag h) (diag k) a b c d =
    ∑ i, ∑ j, (h i : ℂ) * k j * ((a i * b j - b i * a j) * (c i * d j - d i * c j)) := by
  simp only [kn,double_diag,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem kn_norm :
    (kn (diag h) (diag k) (star z) (star w) z w).re =
    ∑ i, ∑ j, h i * k j * ‖z i * w j - w i * z j‖^2 := by
  rw [kn_diag]
  simp only [Complex.re_sum,Pi.star_apply,Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← map_mul,← map_mul,← map_sub,Complex.conj_mul',← Complex.ofReal_pow,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]

theorem kn_nonneg (hp : ∀ i, 0 ≤ h i) (hq : ∀ i, 0 ≤ k i) :
    0 ≤ (kn (diag h) (diag k) (star z) (star w) z w).re := by
  rw [kn_norm]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hp i) (hq j)) (sq_nonneg _)

theorem diag_one : diag (1 : ι → ℝ) = dotProduct := by
  funext a b
  simp [diag,act,dotProduct]

theorem kn_one (a b c d : Vec ι) :
    kn dotProduct dotProduct a b c d = 2 * (space ι).eval a b c d := by
  simp only [kn,space]
  ring

theorem kn_lower (c : ℝ) (hp : ∀ i, c ≤ h i) :
    2 * c * (space ι).sec z w ≤ (kn (diag h) dotProduct (star z) (star w) z w).re := by
  have he : 2 * (space ι).sec z w =
      (kn (diag (1 : ι → ℝ)) (diag 1) (star z) (star w) z w).re := by
    rw [diag_one,kn_one,← Form.sec_cast,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
      zero_mul,sub_zero,Complex.ofReal_re]
  rw [mul_right_comm,he,← diag_one,kn_norm,kn_norm]
  simp only [Pi.one_apply,mul_one,one_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    (mul_comm _ c).trans_le (mul_le_mul_of_nonneg_right (hp i) (sq_nonneg _))

end Pinching

end AncientKRF.Paper.Isotropic
end
