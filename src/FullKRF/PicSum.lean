import FullKRF.PicArea
import FullKRF.PicGram

/-! # Complex coordinate estimates for the square term -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

theorem mass_sum (v : Vec ι) : mass v = ∑ i, ‖v i‖^2 := by
  apply Complex.ofReal_injective
  rw [mass_cast,dotProduct]
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,Pi.star_apply,Complex.star_def,
    Complex.conj_mul']

theorem mass_star (v : Vec ι) : mass (star v) = mass v := by
  rw [mass_sum,mass_sum]
  simp

theorem entry_le {v : Vec ι} (hv : mass v = 1) (i : ι) : ‖v i‖ ≤ 1 := by
  have hi := Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← mass_sum,hv] at hi
  nlinarith only [hi]

theorem sum_bound (u v : Vec ι) (hu : mass u = 1) :
    ‖∑ i, v i * u i‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
  have hle := norm_sum_le (Finset.univ : Finset ι) (fun i => v i * u i)
  simp only [norm_mul] at hle
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖u i‖)
  rw [← mass_sum u,hu,mul_one] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans hcs

theorem dot_le {z w : Vec ι} (hz : mass z = 1) (hw : mass w = 1) : ‖z ⬝ᵥ w‖ ≤ 1 := by
  have hh := sum_bound w z hw
  rw [← mass_sum,hz] at hh
  unfold dotProduct
  nlinarith only [hh]

namespace Form
variable [DecidableEq ι] (R : Form ι)

def square (z w : Vec ι) := ∑ i, ∑ j, ‖R.eval (star z) (star w) (unit i) (unit j)‖^2

theorem square_bound (z w a b : Vec ι) (ha : mass a = 1) (hb : mass b = 1) :
    ‖R.eval (star z) (star w) a b‖^2 ≤ R.square z w := by
  rw [R.skew' _ _ a b, norm_neg,← R.row₄]
  refine (sum_bound a (fun i => R.eval (star z) (star w) b (unit i)) ha).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [R.skew' _ _ b, norm_neg,← R.row₄]
  exact sum_bound b (fun j => R.eval (star z) (star w) (unit i) (unit j)) hb

end Form

end AncientKRF.Paper.Isotropic
end
