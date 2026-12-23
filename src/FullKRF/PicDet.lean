import FullKRF.PicForm

/-! # A second order bound for the complex area along skew variations -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

def det (z w : Vec ι) := (z ⬝ᵥ z) * (w ⬝ᵥ w) - (z ⬝ᵥ w)^2

theorem det_swap (z w : Vec ι) : det z w = det w z := by
  rw [det,det,dotProduct_comm z w,mul_comm]

theorem det_shear (z w : Vec ι) (r : ℂ) : det z (w+r • z) = det z w := by
  simp only [det,dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,dotProduct_comm w z]
  ring

def detCross (z w a b : Vec ι) :=
  (z ⬝ᵥ z)*(b ⬝ᵥ b) + (a ⬝ᵥ a)*(w ⬝ᵥ w) - 2*(z ⬝ᵥ w)*(a ⬝ᵥ b)

theorem det_vary {z w a b : Vec ι} (ha : z ⬝ᵥ a = 0) (hb : w ⬝ᵥ b = 0)
    (hc : z ⬝ᵥ b + w ⬝ᵥ a = 0) (t : ℂ) :
    det (z+t • a) (w+t • b) = det z w + t^2*detCross z w a b + t^4*det a b := by
  simp only [det,detCross,dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,dotProduct_comm a z,dotProduct_comm b w,dotProduct_comm a w,ha,hb,
    eq_neg_of_add_eq_zero_left hc]
  ring

theorem norm_sum {d : ℂ} (hd : d ≠ 0) (u v : ℂ) :
    ‖d + u + v‖ + ‖d + -u + v‖ ≤ 2*‖d‖ + ‖u‖^2/‖d‖ + 2*‖v‖ := by
  have hp := norm_pos_iff.mpr hd
  have hs : ‖d + u‖ ^ 2 + ‖d + -u‖ ^ 2 = 2*‖d‖^2 + 2*‖u‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.neg_re,Complex.neg_im]
    ring
  have hb : ‖d + u‖ + ‖d + -u‖ - 2*‖d‖ ≤ ‖u‖^2/‖d‖ := by
    rw [le_div_iff₀ hp]
    nlinarith only [hs,sq_nonneg (‖d+u‖ - ‖d‖),sq_nonneg (‖d + -u‖ - ‖d‖)]
  linarith only [hb,norm_add_le (d+u) v,norm_add_le (d + -u) v]

theorem area_bound {z w a b : Vec ι} (ha : z ⬝ᵥ a = 0) (hb : w ⬝ᵥ b = 0)
    (hc : z ⬝ᵥ b + w ⬝ᵥ a = 0) (hd : det z w ≠ 0) (t : ℝ) :
    let D := fun s : ℂ => ‖det (z+s • a) (w+s • b)‖
    D t + D (-t) + D (Complex.I*t) + D (-(Complex.I*t)) ≤
      4*‖det z w‖ + t^4 * (2*‖detCross z w a b‖^2/‖det z w‖ + 4*‖det a b‖) := by
  intro D
  have hh := norm_sum hd ((t:ℂ)^2 * detCross z w a b) ((t:ℂ)^4 * det a b)
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    (show Even 4 from by decide).pow_abs] at hh
  dsimp only [D]
  have hi : Complex.I ^ 4 = 1 := by rw [show 4 = 2*2 from rfl,pow_mul,Complex.I_sq]; norm_num
  simp only [det_vary ha hb hc,neg_sq,(show Even 4 from by decide).neg_pow,
    mul_pow,Complex.I_sq,hi,one_mul,neg_mul]
  linear_combination 2 * hh

end AncientKRF.Paper.Isotropic
end
