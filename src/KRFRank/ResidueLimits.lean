import KRFRank.ThreeValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! # Bounds for the two one-sided quadratic contributions -/
noncomputable section
namespace AncientKRF.Soliton
set_option maxHeartbeats 3000000
variable {t L B r : ℝ}

theorem upper_contribution (ht : 0 < t) (hl : t ≤ L) (hb : L < B) (hr : 2*B+t ≤ r) :
    (r+(r-B)+(r-L))^2 / (r*(r-B)*(r-L)) ≤ 9/(r-B) := by
  have h₁ : 0 < r-B := by linarith only [ht,hl,hb,hr]
  have h₂ : 0 < r-L := by linarith only [h₁,hb]
  have h₃ : 0 < r := by linarith only [h₂,hl,ht]
  field_simp
  have hu := pow_le_pow_left₀ (show 0 ≤ r+(r-B)+(r-L) by linarith only [h₁,h₂,h₃])
    (show r+(r-B)+(r-L) ≤ r+2*(r-L) by linarith only [hb]) 2
  linarith only [hu,mul_nonneg (show 0 ≤ L by linarith only [ht,hl])
    (show 0 ≤ 4*(r-L)-r by linarith only [hr,ht,hl,hb])]

theorem lower_contribution (ht : 0 < t) (hl : t ≤ L) (hb : L < B) :
    4*(B-t)/(B*t) ≤ (B+(B-L)-t)^2 / (B*(B-L)*t) := by
  have h₁ := sub_pos.mpr hb
  have h₂ := (ht.trans_le hl).trans hb
  field_simp
  linarith only [sq_nonneg (L-t)]

theorem small_contribution (ht : 0 < t) (hl : t ≤ L) (hb : L < B) (hr : 2*B+t ≤ r)
    (h : (B+(B-L)-t)^2 / (B*(B-L)*t) ≤ (r+(r-B)+(r-L))^2 / (r*(r-B)*(r-L))) :
    B < 3*t := by
  have hk := (lower_contribution ht hl hb).trans (h.trans (upper_contribution ht hl hb hr))
  have h₁ : 0 < r-B := by linarith only [ht,hl,hb,hr]
  have h₂ := (ht.trans_le hl).trans hb
  rw [div_le_div_iff₀ (mul_pos h₂ ht) h₁] at hk
  by_contra! hh
  have h₃ := mul_le_mul_of_nonneg_left (show 4*t ≤ r-B by linarith only [hh,hr])
    (show 0 ≤ 4*(B-t) by linarith only [hl,hb])
  linarith only [h₃,hk,mul_le_mul_of_nonneg_right hh ht.le,sq_pos_of_pos ht]

theorem exact_contribution (ht : 0 < t) (hr : 5*t ≤ r)
    (h : (2*t+(2*t-t)-t)^2 / (2*t*(2*t-t)*t) ≤
      (r+(r-2*t)+(r-t))^2 / (r*(r-2*t)*(r-t))) : r < 6*t := by
  by_contra! hh
  have h₁ : 0 < r-2*t := by linarith only [ht,hr]
  have h₂ : 0 < r-t := by linarith only [ht,hr]
  have h₃ : 0 < r := by linarith only [ht,hr]
  rw [show 2*t-t = t by ring] at h
  have h₄ : (2*t+t-t)^2 / (2*t*t*t) = 2/t := by field_simp; ring
  rw [h₄] at h
  field_simp at h
  have hp : 0 < (r-t)*((r-6*t)*(2*r-t)+3*t^2) :=
    mul_pos h₂ (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hh)
      (by linarith only [hh,ht])) (by positivity))
  linarith only [hp,h]

end AncientKRF.Soliton
end
