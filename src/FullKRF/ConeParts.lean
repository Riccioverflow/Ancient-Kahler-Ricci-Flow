import FullKRF.ConeTrace
import FullKRF.ConeQuadratic

/-! # Bilinear Hamilton terms against a Kulkarni–Nomizu product -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Pinching
variable [DecidableEq ι] (R : Form ι) (h : ι → ℝ)

theorem row_pair (a b c d : Vec ι) :
    (∑ i, ∑ j, R.eval a b (unit i) (unit j) * (c i * d j)) = R.eval a b c d := by
  have he (i j : ι) : R.eval a b (unit i) (unit j) * (c i * d j) =
      c i * (R.eval a b (unit i) (unit j) * d j) := by ring
  simp only [he,← Finset.mul_sum,R.row₄]
  exact dot_linear ⟨⟨fun z => R.eval a b z d,fun _ _ => R.add₃ ..⟩,fun _ _ => R.smul₃ ..⟩ c

theorem row_mix (a b c d : Vec ι) :
    (∑ i, ∑ j, R.eval a (unit i) b (unit j) * (c i * d j)) = R.eval a c b d := by
  have he (i j : ι) : R.eval a (unit i) b (unit j) * (c i * d j) =
      c i * (R.eval a (unit i) b (unit j) * d j) := by ring
  simp only [he,← Finset.mul_sum,R.row₄,R.row₂]

theorem sq_product (a b c d : Vec ι) :
    sq R (product h) a b c d =
      2 * (R.eval a b (act h c) d + R.eval a b c (act h d)) := by
  have he (i j) : (product h).eval c d (unit i) (unit j) =
      act h c i * d j + c i * act h d j - d i * act h c j - act h d i * c j := by
    simp only [product,kn,diag_unit,dot_unit]
    ring
  simp only [sq,he,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,row_pair]
  rw [R.skew' a b d,R.skew' a b (act h d)]
  ring

theorem mix_product (a b c d : Vec ι) :
    mix R (product h) a b c d =
      ric R a b * diag h c d + weighted R h a b * (c ⬝ᵥ d) -
        R.eval a d b (act h c) - R.eval a (act h d) b c := by
  have he (i j) : (product h).eval c (unit i) d (unit j) =
      (if i = j then diag h c d + (h i : ℂ) * (c ⬝ᵥ d) else 0) -
       d i * act h c j - act h d i * c j := by
    have hi : unit i ⬝ᵥ unit j = if i = j then 1 else 0 := by
      rw [unit_dot]
      simp [unit,Pi.single_apply]
    simp only [product,kn,hi,diag_entry]
    simp only [diag_unit,dot_unit,unit_diag,unit_dot]
    split <;> ring
  simp only [mix,he,mul_sub,Finset.sum_sub_distrib,row_mix, mul_ite, mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  unfold ric weighted
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl (fun i _ => by ring)

end Pinching

end AncientKRF.Paper.Isotropic
end
