import FullKRF.ConeWeight

/-! # Ricci and weighted contractions of diagonal Kulkarni–Nomizu products -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Pinching
variable [DecidableEq ι] (R : Form ι) (h : ι → ℝ)

def ric (a b : Vec ι) := ∑ i, R.eval a (unit i) b (unit i)
def weighted (a b : Vec ι) := ∑ i, (h i : ℂ) * R.eval a (unit i) b (unit i)

def tr (h : ι → ℝ) : ℝ := ∑ i, h i

theorem unit_entry (a b : Vec ι) (i : ι) :
    (product h).eval a (unit i) b (unit i) =
      diag h a b + (h i : ℂ) * (a ⬝ᵥ b) - 2 * (act h a i * b i) := by
  have hi : unit i ⬝ᵥ unit i = 1 := by rw [dot_unit]; simp [unit]
  simp only [product,kn,hi,diag_entry,ite_true]
  simp only [diag_unit,unit_diag,dot_unit,unit_dot,act]
  ring

theorem ric_product (a b : Vec ι) :
    ric (product h) a b = ((Fintype.card ι : ℂ) - 2)*diag h a b + (tr h:ℂ) * (a ⬝ᵥ b) := by
  simp only [ric,unit_entry,tr,Complex.ofReal_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum]
  change _ + _ - 2 * diag h a b = _
  ring

theorem weighted_product (a b : Vec ι) :
    weighted (product h) h a b = (tr h : ℂ)*diag h a b +
      (tr (h^2):ℂ) * (a ⬝ᵥ b) - 2 * diag (h^2) a b := by
  have h' (v : ι → ℝ) (w : ℂ) : (tr v : ℂ) * w = ∑ i, (v i : ℂ) * w := by
    simp [tr,Finset.sum_mul]
  rw [h',h',show diag (h^2) a b = ∑ i, act (h^2) a i * b i from rfl,Finset.mul_sum]
  simp only [weighted,unit_entry,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [act,Pi.pow_apply,Complex.ofReal_pow]
  ring

end Pinching

end AncientKRF.Paper.Isotropic
end
