import FullKRF.ConeReaction

/-! # Polarizing the Hamilton quadratic on complex four-tensors -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Pinching
variable [DecidableEq ι] (R S : Form ι)

def difference (R S : Form ι) : Form ι where
  eval a b c d := R.eval a b c d - S.eval a b c d
  add₁ := by intros; rw [R.add₁,S.add₁]; ring
  smul₁ := by intros; rw [R.smul₁,S.smul₁]; ring
  skew := by intros; rw [R.skew,S.skew]; ring
  swap := by intros; rw [R.swap,S.swap]
  real := by intros; rw [map_sub,R.real,S.real]

def sq (a b c d : Vec ι) := ∑ i, ∑ j,
    R.eval a b (unit i) (unit j) * S.eval c d (unit i) (unit j)

def mix (a b c d : Vec ι) := ∑ i, ∑ j,
    R.eval a (unit i) b (unit j) * S.eval c (unit i) d (unit j)

def q (a b c d : Vec ι) :=
  sq R R a b c d + 2 * (mix R R a c b d - mix R R a d b c)

def cross (a b c d : Vec ι) :=
  sq R S a b c d + sq R S c d a b +
  2 * (mix R S a c b d + mix R S b d a c - mix R S a d b c - mix R S b c a d)

theorem subtract_q (a b c d : Vec ι) :
    q (difference R S) a b c d = q R a b c d - cross R S a b c d + q S a b c d := by
  simp only [q,cross,sq,mix,difference,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem self_cross (a b c d : Vec ι) : cross R R a b c d = 2 * q R a b c d := by
  simp only [cross,sq,q,mix,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem q_sec (z w : Vec ι) : (q R (star z) (star w) z w).re = R.reaction z w := by
  simp only [q,sq,mix,Form.reaction,Form.square,sharp,Form.gram,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.of_apply,
    Complex.re_sum,Complex.add_re,Complex.sub_re,Complex.mul_re 2,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hr := R.real (star z) (star w) (unit i) (unit j)
  rw [star_star,star_star,unit_real,unit_real] at hr
  rw [← hr,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]

end Pinching

end AncientKRF.Paper.Isotropic
end
