import KRFRank.ArctanRadial
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Stereographic change of radius and polar coordinates on the plane -/
noncomputable section
namespace AncientKRF.TwoPlanes
open Real

def sphereRadius (k r : ℝ) := 2 * Real.arctan (r/2) / k
def sphereSlope (k r : ℝ) := (1 / (1 + (r/2)^2)) / k
def unitPhase (θ : ℝ) : ℂ := Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I

variable {k r θ : ℝ} {z : ℂ}

theorem sphereRadius_pos (hk : 0 < k) (hr : 0 < r) : 0 < sphereRadius k r :=
  div_pos (mul_pos (by norm_num) (Real.arctan_pos.mpr (by positivity))) hk

theorem sphereSlope_pos (hk : 0 < k) (r : ℝ) : 0 < sphereSlope k r := by
  unfold sphereSlope
  positivity

theorem sphereRadius_deriv (k r : ℝ) : HasDerivAt (sphereRadius k) (sphereSlope k r) r := by
  have h := ((((hasDerivAt_id' r).div_const 2).arctan).const_mul 2).div_const k
  refine h.congr_deriv ?_
  unfold sphereSlope
  ring

theorem sphereRadius_sine (hk : 0 < k) (r : ℝ) :
    Real.sin (k * sphereRadius k r) / k = r * sphereSlope k r := by
  have ha : 0 < 1 + (r/2)^2 := by positivity
  rw [sphereRadius,mul_div_cancel₀ _ hk.ne',Real.sin_two_mul,Real.sin_arctan,
    Real.cos_arctan,sphereSlope]
  rw [mul_assoc,div_mul_div_comm,← sq,Real.sq_sqrt ha.le]
  ring

theorem sphereRadius_reciprocal (hr : 0 < r) (k : ℝ) :
    sphereRadius k (4/r) = Real.pi/k - sphereRadius k r := by
  unfold sphereRadius
  rw [show 4/r/2 = (r/2)⁻¹ by field_simp; ring,Real.arctan_inv_of_pos (by positivity)]
  ring

@[simp] theorem unitPhase_re (θ : ℝ) : (unitPhase θ).re = Real.cos θ := by
  simp [unitPhase, -Complex.ofReal_cos]

@[simp] theorem unitPhase_im (θ : ℝ) : (unitPhase θ).im = Real.sin θ := by
  simp [unitPhase, -Complex.ofReal_sin]

theorem unitPhase_norm (θ : ℝ) : ‖unitPhase θ‖ = 1 := by
  have hh := Complex.sq_norm (unitPhase θ)
  rw [Complex.normSq_apply,unitPhase_re,unitPhase_im,← sq,← sq,Real.cos_sq_add_sin_sq] at hh
  nlinarith [norm_nonneg (unitPhase θ)]

theorem unitPhase_derivative (θ : ℝ) : HasDerivAt unitPhase (Complex.I * unitPhase θ) θ := by
  refine (((Real.hasDerivAt_cos θ).smul_const (1:ℂ)).add
    ((Real.hasDerivAt_sin θ).smul_const Complex.I)).congr_deriv ?_
  apply Complex.ext <;> simp [-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem unitPhase_arg (hz : z ≠ 0) : ‖z‖ • unitPhase z.arg = z := by
  have hn := norm_ne_zero_iff.mpr hz
  apply Complex.ext <;> simp [Complex.cos_arg hz,Complex.sin_arg,mul_div_cancel₀ _ hn]

theorem unitPhase_reciprocal (hr : 0 < r) (θ : ℝ) :
    (4 : ℂ) / (r • unitPhase θ) = (4/r : ℝ) • unitPhase (-θ) := by
  have hz : unitPhase θ ≠ 0 := norm_ne_zero_iff.mp (by rw [unitPhase_norm]; norm_num)
  have he : unitPhase (-θ) * unitPhase θ = 1 := by
    apply Complex.ext
    · simp [← sq,neg_mul,Real.cos_sq_add_sin_sq]
    simp [mul_comm]
  rw [div_eq_iff (smul_ne_zero hr.ne' hz),smul_mul_assoc,mul_smul_comm,he,smul_smul,
    div_mul_cancel₀ _ hr.ne']
  simp

end AncientKRF.TwoPlanes
end
