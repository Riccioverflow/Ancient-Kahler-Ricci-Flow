import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Newton transforms for real spectra counted with complex multiplicity -/
noncomputable section
open Finset
namespace AncientKRF.Soliton.Newton
set_option maxHeartbeats 650000

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {s : ℕ → ℝ}


def remove (s : ℕ → ℝ) (a : ℝ) : ℕ → ℝ
  | 0 => s 0
  | k+1 => s (k+1) - a * remove s a k

theorem remove_succ (s : ℕ → ℝ) (a : ℝ) (k : ℕ) :
    remove s a (k+1) = s (k+1) - a * remove s a k := rfl

theorem remove_commute (s : ℕ → ℝ) (a b : ℝ) (k : ℕ) :
    remove (remove s a) b k = remove (remove s b) a k := by
  have he (i : ℕ) : a * remove s a i - b * remove s b i =
      (a-b) * remove (remove s a) b i := by
    induction i with
    | zero => simp only [remove]; ring
    | succ i hi =>
      rw [remove_succ (remove s a),remove_succ s a,remove_succ s b]
      linear_combination -b * hi
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [remove_succ (remove s a),remove_succ (remove s b),← ih,remove_succ s a,remove_succ s b]
    linarith only [he k]

structure TraceLaw (d : ι → ℝ) (s : ℕ → ℝ) : Prop where
  first : s 0 = 1
  step : ∀ k : ℕ, ∑ i, d i * remove s (d i) k = 2*((k:ℝ)+1)*s (k+1)

theorem remove_trace (h : TraceLaw d s) (a : ℝ) (k : ℕ) :
    ∑ i, d i * remove (remove s a) (d i) k -
      2*a * remove (remove s a) a k = 2*((k:ℝ)+1) * remove s a (k+1) := by
  induction k with
  | zero =>
    have he := h.step 0
    simp only [remove,Nat.cast_zero] at he ⊢
    linarith only [he]
  | succ k ih =>
    have he (i : ι) : d i * remove (remove s a) (d i) (k+1) =
        d i * remove s (d i) (k+1) - a * (d i * remove (remove s a) (d i) k) := by
      rw [remove_commute s a (d i) (k+1),remove_succ (remove s (d i)) a,
        remove_commute s (d i) a k]
      ring
    simp_rw [he]
    rw [sum_sub_distrib,← mul_sum,h.step,remove_succ (remove s a) a,remove_succ s a (k+1)]
    push_cast
    linear_combination -a * ih

end AncientKRF.Soliton.Newton
end
