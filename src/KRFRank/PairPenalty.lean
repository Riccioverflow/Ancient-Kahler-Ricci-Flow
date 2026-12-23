import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-! # A lower bound on the quadratic coefficient of a perturbed quartic at a contact -/
noncomputable section
namespace AncientKRF.TwoPlanes

private theorem leading_bound {x y : ℝ} (h : ∀ r : ℝ, 0 ≤ x + r^2 * y) : 0 ≤ y := by
  by_contra! hn
  let s := x / (-y) + 1
  have he : (s-1)*(-y) = x := by
    unfold s
    rw [add_sub_cancel_right,div_mul_cancel₀ _ (by linarith)]
  have hs : s-1 < s^2 := by nlinarith [sq_nonneg (s-1/2)]
  linarith only [h s,he,mul_lt_mul_of_pos_right hs (neg_pos.mpr hn)]

theorem pair_penalty {c w d b m q ε k y C : ℝ}
    (hc : 0 ≤ c) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hb : b ≤ C)
    (hw : ∀ t : ℝ, 0 ≤ t^2 + t*d + w)
    (ht : -C * (d^2 + d*d + w) ≤ d^2*b + d*m + q)
    (hp : ∀ t : ℝ,
      c * (t^2 + t*d + w)^2 +
        ε * (t^2 + t*d + w) * (t^2*b + t*m + q - b*(t^2 + t*d + w)) +
      (c * ((-t)^2 + (-t)*d + w)^2 +
        ε * ((-t)^2 + (-t)*d + w) * ((-t)^2*b + (-t)*m + q - b*((-t)^2 + (-t)*d + w))) ≤
      2 * (t^4*c + k + t^2*y)) :
    -(18*C*ε) * w ≤ y := by
  have hw' : 0 ≤ w := by simpa using hw 0
  have hd : d^2 ≤ 4*w := by linarith only [hw (-d/2)]
  have hh : 0 ≤ y - c*(d^2 + 2*w) - ε*(q+d*m-b*(w+d^2)) := by
    apply leading_bound (x := k - c*w^2 - ε*w*(q-b*w))
    intro t
    linarith only [hp t]
  have hs : -(18*C)*w ≤ q+d*m-b*(w+d^2) := by
    have hr := mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*d^2+w by positivity)
    linarith only [hr,ht,mul_le_mul_of_nonneg_left hd hC]
  linarith only [hh,mul_le_mul_of_nonneg_left hs hε,
    mul_nonneg hc (show 0 ≤ d^2+2*w by positivity)]

end AncientKRF.TwoPlanes
end
