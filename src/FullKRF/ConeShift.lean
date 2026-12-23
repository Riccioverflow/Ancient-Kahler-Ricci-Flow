import FullKRF.ConeTrace

/-! # The Ricci deformation and its traces -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Pinching
variable (l : ι → ℝ) (s : ℝ)

def correction (i : ι) := s * l i - s^2 / 2 * tr l
def excess (i : ι) := l i - s * tr l

theorem tr_correction :
    tr (correction l s) = s * tr l - (Fintype.card ι : ℝ) * (s^2/2 * tr l) := by
  simp only [tr,correction,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Finset.mul_sum]

theorem tr_correction_sq :
    tr (correction l s ^ 2) =
      s^2 * tr (l^2) - s^3 * tr l ^ 2 + (Fintype.card ι : ℝ)* (s^4/4 * tr l ^ 2) := by
  have hh (i : ι) : (correction l s ^ 2) i =
      s^2 * (l^2) i - (s^3 * tr l)*l i + s^4/4 * tr l ^ 2 := by
    simp only [Pi.pow_apply,correction]
    ring
  rw [tr,Finset.sum_congr rfl (fun i _ => hh i)]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum]
  unfold tr
  ring

theorem diag_correction (z w : Vec ι) :
    diag (correction l s) z w = s * diag l z w - (s:ℂ)^2 / 2 * tr l * (z ⬝ᵥ w) := by
  simp only [diag,act,dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold correction
  push_cast
  ring

theorem diag_excess (z w : Vec ι) :
    diag (excess l s) z w = diag l z w - (s:ℂ) * tr l * (z ⬝ᵥ w) := by
  simp only [diag,act,dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold excess
  push_cast
  ring

theorem diag_correction_sq (z w : Vec ι) :
    diag (correction l s ^ 2) z w = (s:ℂ)^2 * diag (l^2) z w -
      (s:ℂ)^3 * tr l * diag l z w + (s:ℂ)^4 / 4 * (tr l:ℂ)^2 * (z ⬝ᵥ w) := by
  simp only [diag,act,dotProduct,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.pow_apply,correction]
  push_cast
  ring

theorem weighted_correction [DecidableEq ι] (R : Form ι) (z w : Vec ι) :
    weighted R (correction l s) z w =
      s * weighted R l z w - (s:ℂ)^2 / 2 * tr l * ric R z w := by
  simp only [weighted,ric,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold correction
  push_cast
  ring

end Pinching

end AncientKRF.Paper.Isotropic
end
