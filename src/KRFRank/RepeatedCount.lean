import KRFRank.ThreeValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Nonintegrality of the number of symmetric saddles for repeated fastest weights -/
noncomputable section
namespace AncientKRF.Soliton
set_option maxHeartbeats 3000000
variable {t L B r : ℝ}

variable {a c s : ℝ} {N : ℕ}

theorem repeated_terms (ha : 0 < a) (hc : 0 < c) (he : a+c = r) (ho : c < a)
    (hs : s = c ∨ s = c-a) :
    (2*(a+r+r)/(a*r*r) + 2*(c+r+r)/(c*r*r) + 2*(-a+c+s)/(-a*c*s) = 4/r^2) ∨
    (2*(a+r+r)/(a*r*r) + 2*(c+r+r)/(c*r*r) + 2*(-a+c+s)/(-a*c*s) = 4/r^2 + 2/c^2) := by
  subst r
  rcases hs with e|e
  · right
    subst s
    field_simp
    ring
  left
  subst s
  have hn : c-a ≠ 0 := sub_ne_zero.mpr ho.ne
  field_simp
  ring

theorem repeated_count (ht : 0 < t) (hc : t ≤ c) (hr : 2*c < r)
    (hgap : c = t ∨ 2*t ≤ c)
    (he : (N:ℝ)*(2/t^2) = 4/r^2 ∨ (N:ℝ)*(2/t^2) = 4/r^2 + 2/c^2) : False := by
  have hc' : 0 < c := ht.trans_le hc
  have hr' : 0 < r := by linarith only [hr,hc']
  have hl : 4/r^2 < 1/t^2 := by
    field_simp
    nlinarith only [hr,hc,ht]
  have hh : (0:ℝ) < N := by
    apply pos_of_mul_pos_left _ (show 0 ≤ 2/t^2 by positivity)
    rcases he with h|h <;> rw [h] <;> positivity
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (show 0 < N by exact_mod_cast hh)
  have h₁ := mul_le_mul_of_nonneg_right hn (show 0 ≤ 2/t^2 by positivity)
  have hd : 2/t^2 = 2*(1/t^2) := by ring
  rcases he with e|e
  · linarith only [hd,hl,h₁,e,show 0 < 1/t^2 by positivity]
  rcases hgap with h|h
  · subst c
    have h₂ : (1:ℝ) < N := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2/t^2 by positivity)
      rw [e,one_mul]
      exact lt_add_of_pos_left _ (by positivity)
    have h₃ : 2 ≤ (N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (show 1 < N by exact_mod_cast h₂)
    have h₄ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 2/t^2 by positivity)
    linarith only [hd,hl,h₄,e,show 0 < 1/t^2 by positivity]
  have hh' : 2/c^2 ≤ 1/t^2 := by
    field_simp
    nlinarith only [h,ht]
  linarith only [hd,hl,h₁,e,hh']

end AncientKRF.Soliton
end
