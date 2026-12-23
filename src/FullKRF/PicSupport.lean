import FullKRF.PicArea
import FullKRF.PicSharp

/-! # Isotropic tests, the determinant penalty and the shifted curvature cone -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

theorem isotropic_shear (z w : Vec ι) (hw : w ⬝ᵥ w ≠ 0) :
    ∃ t : ℂ, (z + t • w) ⬝ᵥ (z + t • w) = 0 := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (-(det z w)) (by decide : 0 < 2)
  refine ⟨(d-z ⬝ᵥ w)/(w ⬝ᵥ w),?_⟩
  simp only [dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,dotProduct_comm w z]
  unfold det at hd
  field_simp
  linear_combination hd

theorem orth_shear (z w : Vec ι) : ∃ t : ℂ, star z ⬝ᵥ (w+t • z) = 0 := by
  by_cases hz : z = 0
  · exact ⟨0,by simp [hz]⟩
  refine ⟨-(star z ⬝ᵥ w)/(star z ⬝ᵥ z),?_⟩
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ (mass_ne hz),add_neg_cancel]

theorem det_null {z : Vec ι} (hz : z ⬝ᵥ z = 0) (w : Vec ι) :
    ‖det z w‖ = ‖z ⬝ᵥ w‖^2 := by rw [det,hz,zero_mul,zero_sub,norm_neg,norm_pow]

namespace Form
variable {R : Form ι} {z w : Vec ι} {α δ : ℝ}

theorem supports_of_null (h : ∀ z w, z ⬝ᵥ z = 0 → 0 ≤ R.sec z w + α * ‖z ⬝ᵥ w‖^2) :
    R.Supports α := by
  intro z w
  by_cases hw : w ⬝ᵥ w = 0
  · rw [R.sec_swap,det_swap,det_null hw]
    exact h _ _ hw
  obtain ⟨t,ht⟩ := isotropic_shear z w hw
  have hh := h _ w ht
  rw [← det_null ht,R.sec_swap,det_swap,R.sec_shear,det_shear,R.sec_swap,det_swap] at hh
  exact hh

def test (R : Form ι) (α δ : ℝ) (z w : Vec ι) :=
  R.sec z w + α * ‖z ⬝ᵥ w‖^2 + δ * (mass z * mass w)

theorem supports_shift (h : ∀ z w, z ⬝ᵥ z = 0 → 0 ≤ R.test α δ z w) :
    (R.shift δ).Supports α := by
  apply supports_of_null
  intro z w hz
  obtain ⟨t,ht⟩ := orth_shear z w
  rw [← (R.shift δ).sec_shear z w t,← det_null hz,← det_shear z w t,det_null hz,
    shift_sec,ht,norm_zero]
  have hh := h z (w+t • z) hz
  unfold test at hh
  linarith only [hh]

theorem shifted_contact (h : ∀ z w, z ⬝ᵥ z = 0 → 0 ≤ R.test α δ z w)
    (hδ : 0 ≤ δ) (hz : z ⬝ᵥ z = 0) (he : R.test α δ z w = 0) :
    (R.shift δ).sec z w + α * ‖det z w‖ = 0 := by
  apply le_antisymm _ (supports_shift h _ _)
  rw [shift_sec,det_null hz]
  unfold test at he
  linarith only [he,mul_nonneg hδ (sq_nonneg ‖star z ⬝ᵥ w‖)]

end Form

end AncientKRF.Paper.Isotropic
end
