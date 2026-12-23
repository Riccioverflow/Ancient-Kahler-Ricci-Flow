import FullKRF.PicRow
import FullKRF.PicError

/-! # The curvature reaction at an isotropic contact for the real Ricci flow -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

def cost (n : ℕ) (L : ℝ) := (n : ℝ)^2 * (4 * (4*L+4)) + 1

theorem cost_pos (n : ℕ) {L : ℝ} (hL : 0 ≤ L) : 0 < cost n L := by
  unfold cost
  positivity

namespace Form
variable {R : Form ι} {α δ L : ℝ} {z w : Vec ι}

theorem det_ne_contact (h : z ⬝ᵥ w = 0 → 0 ≤ R.sec z w) (hz : z ⬝ᵥ z = 0)
    (hu : mass z = 1) (hv : mass w = 1)
    (he : R.test α δ z w = 0) (hδ : 0 < δ) : det z w ≠ 0 := by
  intro hd
  rw [det,hz,zero_mul,zero_sub,neg_eq_zero,sq_eq_zero_iff] at hd
  rw [test,hu,hv,hd,norm_zero] at he
  linarith only [he,h hd,hδ]

variable [DecidableEq ι]

theorem square_contact (h : ∀ v, 0 ≤ R.test α δ z v)
    (he : R.test α δ z w = 0) (hu : mass z = 1)
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) : α^2 * ‖z ⬝ᵥ w‖^2 ≤ R.square z w := by
  have hh := R.square_bound z w z (star z) hu ((mass_star z).trans hu)
  rw [row h he hu,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg hα hδ),Complex.norm_conj,mul_pow] at hh
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hα (le_add_of_nonneg_right hδ) 2) (sq_nonneg _)).trans hh

def reaction (R : Form ι) (z w : Vec ι) := R.square z w + 2 * sharp (R.gram z w)

theorem reaction_contact (hr : R.Bound L) (hp : z ⬝ᵥ w = 0 → 0 ≤ R.sec z w)
    (hz : z ⬝ᵥ z = 0) (hu : mass z = 1) (hv : mass w = 1)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : ∀ a b, a ⬝ᵥ a = 0 → 0 ≤ R.test α δ a b)
    (he : R.test α δ z w = 0) :
    α^2 * ‖z ⬝ᵥ w‖^2 < R.reaction z w + cost (Fintype.card ι) L * δ := by
  have hd := det_ne_contact hp hz hu hv he hδ
  have hs := sharp_contact (supports_shift h) hα (shifted_contact h hδ.le hz he) hd
  have hl := sharp_error hr hu hv hδ.le hδ'
  have hq := square_contact (fun b => h z b hz) he hu hα hδ.le
  unfold reaction cost
  linarith only [hs,hl,hq,hδ]

end Form

end AncientKRF.Paper.Isotropic
end
