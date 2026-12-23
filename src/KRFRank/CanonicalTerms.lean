import KRFRank.ThreeValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Vanishing linear and fourth moments of four prescribed spectra -/
noncomputable section
namespace AncientKRF.Soliton
set_option maxHeartbeats 3000000
variable {t L B r : ℝ}

variable {a b c d : ℝ}

theorem canonical_terms (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (he : a+d = r) (hf : b+c = r) :
    (2*(b+a+r)/(b*a*r) + 2*(d+c+r)/(d*c*r) +
      (2*(-b+c+(a-b))/(-b*c*(a-b)) + 2*(-d+a+(c-d))/(-d*a*(c-d))) = 0) ∧
    ((2*(b+a+r))^4/(b*a*r) - (2*(d+c+r))^4/(d*c*r) +
      ((2*(-b+c+(a-b)))^4/(-b*c*(a-b)) - (2*(-d+a+(c-d)))^4/(-d*a*(c-d))) = 0) := by
  have hb := ha.trans hab
  have hd : 0 < d := by linarith only [he,hf,hc,hab]
  have hr : 0 < r := he ▸ add_pos ha hd
  have h₁ := (sub_neg.mpr hab).ne
  rw [show c-d = a-b by linarith only [he,hf]]
  constructor <;> field_simp <;> rw [← hf,show d = b+c-a by linarith only [he,hf]] <;> ring

end AncientKRF.Soliton
end
