import FullKRF.ConeBound

/-! # Testing the deformed form on Hermitian orthonormal planes -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Pinching

structure Ortho (z w : Vec ι) : Prop where
  first : mass z = 1
  second : mass w = 1
  perp : star z ⬝ᵥ w = 0

variable {R : Form ι} {z w : Vec ι}
theorem Ortho.rev (h : Ortho z w) : star w ⬝ᵥ z = 0 := by
  rw [star_dotProduct w z,h.perp,star_zero]

theorem Ortho.space (h : Ortho z w) : (Isotropic.space ι).sec z w = 1 := by
  rw [space_sec,h.first,h.second,h.perp,norm_zero]
  norm_num

theorem Ortho.kn (h : Ortho z w) (A : Vec ι → Vec ι → ℂ) :
    Pinching.kn A dotProduct (star z) (star w) z w = A (star z) z + A (star w) w := by
  rw [Pinching.kn,h.rev,h.perp,← mass_cast,← mass_cast,h.first,h.second]
  simp

omit [Fintype ι] in
theorem scale_sec (R : Form ι) (z w : Vec ι) (r s : ℝ) :
    R.sec ((r:ℂ) • z) ((s:ℂ) • w) = (r^2*s^2) * R.sec z w := by
  simp only [Form.sec,star_smul,Complex.star_def,Complex.conj_ofReal,
    Form.smul₁,Form.smul₂,Form.smul₃,Form.smul₄,Complex.re_ofReal_mul]
  ring

theorem normalize (hz : z ≠ 0) : ∃ r : ℝ, 0 < r ∧ mass ((r:ℂ) • z) = 1 := by
  have hp := mass_pos hz
  let r := (Real.sqrt (mass z))⁻¹
  have hr : r^2 * mass z = 1 := by unfold r; rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  refine ⟨r,inv_pos.mpr (Real.sqrt_pos.mpr hp),?_⟩
  rw [mass,star_smul,Complex.star_def,Complex.conj_ofReal,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  rw [← mul_assoc,← pow_two]
  exact hr

theorem of_ortho (h : ∀ z w, Ortho z w → 0 ≤ R.sec z w) : R.PositiveCone := by
  intro z w
  obtain ⟨t,ht⟩ := orth_shear z w
  rw [← R.sec_shear z w t]
  generalize w + t • z = a at *
  by_cases hz : z = 0
  · have he := scale_sec R z a 0 1
    simp [hz] at he
    rw [hz,he]
  by_cases ha : a = 0
  · have he := scale_sec R z a 1 0
    simp [ha] at he
    rw [ha,he]
  obtain ⟨r,hr,hr'⟩ := normalize hz
  obtain ⟨s,hs,hs'⟩ := normalize ha
  have hh := h _ _ ⟨hr',hs',by rw [star_smul,smul_dotProduct,dotProduct_smul,ht,smul_zero,smul_zero]⟩
  rw [scale_sec] at hh
  exact nonneg_of_mul_nonneg_right hh (by positivity)

end Pinching

end AncientKRF.Paper.Isotropic
end
