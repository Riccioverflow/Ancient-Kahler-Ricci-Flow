import FullKRF.PicGram

/-! # Averaging the complex curvature over four phases -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Form
variable (R : Form ι)
omit [Fintype ι]

def varying (z w a b : Vec ι) (s : ℂ) := R.sec (z+s • a) (w+s • b)

private theorem expand_pair (z w a b : Vec ι) (s : ℂ) :
    (R.varying z w a b s : ℂ) + (R.varying z w a b (-s) : ℂ) =
      2 * R.sec z w + 2 * (star s * s) * R.mixed z w a b +
      2 * (star s * s)^2 * R.sec a b +
      2 * s^2 * R.eval (star z) (star w) a b +
      2 * (star s)^2 * R.eval (star a) (star b) z w := by
  simp only [varying,R.sec_cast,star_add,star_smul,star_neg,
    R.add₁,R.add₂,R.add₃,R.add₄,R.smul₁,R.smul₂,R.smul₃,R.smul₄,mixed]
  ring

theorem phase (z w a b : Vec ι) (t : ℝ) :
    let f := R.varying z w a b
    f t + f (-t) + f (Complex.I*t) + f (-(Complex.I*t)) =
      4 * R.sec z w + 4 * t^2 * (R.mixed z w a b).re + 4 * t^4 * R.sec a b := by
  intro f
  have hI : star (Complex.I * (t:ℂ)) * (Complex.I*t) = (t:ℂ)^2 := by
    rw [star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
    linear_combination -(t:ℂ)^2 * Complex.I_sq
  have h : ((f t + f (-t) + f (Complex.I*t) + f (-(Complex.I*t)) : ℝ) : ℂ) =
      (4:ℂ)*R.sec z w + 4*(t:ℂ)^2 * R.mixed z w a b + 4*(t:ℂ)^4 * R.sec a b := by
    unfold f
    push_cast
    rw [add_assoc (_ + _), R.expand_pair, R.expand_pair,hI,
      star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_I,
      mul_pow Complex.I,mul_pow (t:ℂ) (-Complex.I),neg_sq,Complex.I_sq]
    ring
  have hr := congrArg Complex.re h
  simpa only [← Complex.ofReal_ofNat,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re,
    Complex.add_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] using hr

end Form

end AncientKRF.Paper.Isotropic
end
