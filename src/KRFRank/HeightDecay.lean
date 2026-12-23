import KRFRank.UniformEscape
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! # Geometric decay from both ends of a finite ascent -/
noncomputable section
open Set Filter Function
open scoped Topology

namespace AncientKRF.Soliton.Band
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X]

variable {r δ : ℝ} {i j n : ℕ} {u : ℕ → ℝ}


def weight (r : ℝ) (n j : ℕ) : ℝ := r^j + r^(n-(j+1))
def clock (r : ℝ) (n j : ℕ) : ℝ := r^(n-j) - r^j

theorem decay_rate {A : ℝ} (ha : 0 < A) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x y : ℝ, x ≤ y → |x| ≤ A*(y-x) →
      -y ≤ r^2 * (-x) ∧ x ≤ r^2 * y := by
  have hp : 0 < A+1 := by positivity
  have hh := div_pos ha hp
  refine ⟨Real.sqrt (A/(A+1)),Real.sqrt_pos.mpr hh,?_,fun x y hxy h => ?_⟩
  · have hl : A/(A+1) < 1 := (div_lt_one hp).mpr (lt_add_one A)
    nlinarith only [hl,Real.sq_sqrt hh.le]
  rw [Real.sq_sqrt hh.le,div_mul_eq_mul_div,div_mul_eq_mul_div]
  constructor <;> apply (le_div_iff₀ hp).mpr <;> linarith only [hxy,(abs_le.mp h).1,(abs_le.mp h).2]

theorem from_left (h : ∀ j < n, -u (j+1) ≤ r^2 * (-u j)) (hl : -u 0 ≤ δ^2)
    (hi : i ≤ n) : -u i ≤ δ^2 * (r^i)^2 := by
  induction i with
  | zero => simpa using hl
  | succ i ih =>
    refine (h i hi).trans ((mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi))
      (sq_nonneg r)).trans_eq ?_)
    rw [pow_succ]
    ring

theorem from_right (h : ∀ j < n, u j ≤ r^2 * u (j+1)) (hr : u n ≤ δ^2)
    (hi : i ≤ n) : u i ≤ δ^2 * (r^(n-i))^2 := by
  induction hi using Nat.decreasingInduction with
  | self => simpa using hr
  | of_succ i hi ih =>
    refine (h i hi).trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg r)).trans_eq ?_)
    rw [show n-i = n-(i+1)+1 by omega,pow_succ]
    ring

theorem increment (hr : 0 < r)
    (h : ∀ j < n, -u (j+1) ≤ r^2 * (-u j) ∧ u j ≤ r^2 * u (j+1))
    (hl : -u 0 ≤ δ^2) (hu : u n ≤ δ^2) (hi : i < n) :
    u (i+1) - u i ≤ (δ * weight r n i)^2 := by
  have h₁ := from_left (fun j hj => (h j hj).1) hl hi.le
  have h₂ := from_right (fun j hj => (h j hj).2) hu (show i+1 ≤ n from hi)
  have ht : 0 ≤ δ^2 * r^i * r^(n-(i+1)) := by positivity
  unfold weight
  linarith only [h₁,h₂,ht]


end AncientKRF.Soliton.Band
end
