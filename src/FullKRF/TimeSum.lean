import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the Type-I distance cost on ancient intervals -/
noncomputable section
namespace AncientKRF.Paper
set_option maxHeartbeats 500000

/-- On a window of length at most one, both square roots are controlled by
the denominator at the right endpoint. -/
theorem short_sqrt_cost {s t A : ℝ} (hst : s ≤ t) (ht : t ≤ 0) (hlen : t-s ≤ 1)
    (ha : 0 ≤ A) :
    Real.sqrt (A / (1+|t|)) * (t-s) ≤
      2 * Real.sqrt A * (Real.sqrt |s| - Real.sqrt |t|) := by
  have hs : s ≤ 0 := hst.trans ht
  rw [abs_of_nonpos ht,abs_of_nonpos hs,Real.sqrt_div ha,div_mul_eq_mul_div]
  have hpos : 0 < Real.sqrt (1 + -t) := Real.sqrt_pos.mpr (by linarith)
  have hsum : Real.sqrt (-s) + Real.sqrt (-t) ≤ 2 * Real.sqrt (1 + -t) := by
    rw [two_mul]
    exact add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
  have hd : 0 ≤ Real.sqrt (-s) - Real.sqrt (-t) := sub_nonneg.mpr
    (Real.sqrt_le_sqrt (neg_le_neg hst))
  have he : t-s = (Real.sqrt (-s) - Real.sqrt (-t)) * (Real.sqrt (-s) + Real.sqrt (-t)) := by
    rw [mul_comm,← sq_sub_sq,Real.sq_sqrt (neg_nonneg.mpr hs),Real.sq_sqrt (neg_nonneg.mpr ht)]
    ring
  apply (div_le_iff₀ hpos).mpr
  rw [he]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hd)
    (Real.sqrt_nonneg A)).trans_eq (by ring)

/-- A finite partition argument; the comparison also includes terminal time zero. -/
theorem telescope_cost {d : ℝ → ℝ} {C : ℝ}
    (step : ∀ a b : ℝ, a ≤ b → b ≤ 0 → b-a ≤ 1 →
      d a - d b ≤ C * (Real.sqrt |a| - Real.sqrt |b|))
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) :
    d s - d t ≤ C * (Real.sqrt |s| - Real.sqrt |t|) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (t-s)
  induction k generalizing s with
  | zero =>
    have he : s = t := by simp only [Nat.cast_zero] at hk; linarith
    simp [he]
  | succ k ih =>
    by_cases he : t-s ≤ 1
    · exact step s t hst ht he
    have h₁ := step s (s+1) (by linarith) (by linarith) (by linarith)
    have h₂ := ih (s := s+1) (by linarith) (by push_cast at hk; linarith)
    linarith only [h₁,h₂]

end AncientKRF.Paper
end
