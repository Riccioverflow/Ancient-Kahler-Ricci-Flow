import KRFRank.LineDerivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Cancelling the leading singularity in a linear localization test -/
noncomputable section
namespace AncientKRF.Soliton
set_option maxHeartbeats 1100000

theorem linear_scale_estimate {w ε c z C : ℝ} (x h : ℝ)
    (hw : 0 ≤ w) (hε : 0 < ε) (hc : 0 < c) (hz : c*w ≤ -z)
    (hC : 2 * |h| / c + |x| ≤ C) :
    |ε * (-(h * (w + ε)⁻¹^2) + x*z*(w + ε)⁻¹^3) -
      (ε/2 * (-(h * (w + ε/2)⁻¹^2) + x*z*(w + ε/2)⁻¹^3)) / 2| ≤
    C * -(ε * (z * (w + ε)⁻¹^3)) := by
  let d := w + ε
  let t := d / (d + w)
  have hd : 0 < d := by unfold d; positivity
  have hdz : 0 < d + w := by positivity
  have ht : 0 < t := div_pos hd hdz
  have ht' : t ≤ 1 := (div_le_one hdz).mpr (le_add_of_nonneg_right hw)
  have he : d * (1 - t^2) = w * t * (1+t) := by
    unfold t
    field_simp
    ring
  have hb : |d * (1 - t^2)| ≤ 2 * w := by
    rw [he,abs_of_nonneg (by positivity)]
    calc
      _ ≤ w * 1 * (1+1) := by gcongr
      _ = _ := by ring
  have hh : |1 - 2*t^3| ≤ 1 := by
    have hu := pow_le_one₀ ht.le ht' (n := 3)
    exact abs_le.mpr ⟨by linarith,by linarith [show 0 ≤ t^3 by positivity]⟩
  have hn : 0 ≤ -z := (mul_nonneg hc.le hw).trans hz
  have he' : (w + ε/2)⁻¹ = 2*t*d⁻¹ := by
    have hh' : w + ε/2 = (d+w)/2 := by dsimp [d]; ring
    rw [hh']
    unfold t
    field_simp
  rw [he']
  change |ε * (-(h * d⁻¹^2) + x*z*d⁻¹^3) -
      ε/2 * (-(h * (2*t*d⁻¹)^2) + x*z*(2*t*d⁻¹)^3) / 2| ≤ C * -(ε * (z * d⁻¹^3))
  have heq : ε * (-(h * d⁻¹^2) + x*z*d⁻¹^3) -
      ε/2 * (-(h * (2*t*d⁻¹)^2) + x*z*(2*t*d⁻¹)^3) / 2 =
      ε*d⁻¹^3 * (-h * (d * (1-t^2)) + x*z * (1-2*t^3)) := by
    field_simp
    ring
  rw [heq,abs_mul,abs_of_pos (by positivity : 0 < ε*d⁻¹^3),
    show C * -(ε * (z * d⁻¹^3)) = ε*d⁻¹^3 * (C * -z) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg,abs_mul (x*z),abs_mul x z,abs_of_nonpos (show z ≤ 0 by linarith only [hn])]
  calc
    _ ≤ |h| * (2*w) + |x| * -z * 1 := by gcongr
    _ = 2 * |h| / c * (c*w) + |x| * -z := by field_simp
    _ ≤ 2 * |h| / c * -z + |x| * -z := by gcongr
    _ ≤ C * -z := by rw [← add_mul]; gcongr

end AncientKRF.Soliton
end
