import KRFRank.NewtonRemove
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # The diagonal first variation, including repeated eigenvalues -/
noncomputable section
open Finset
namespace AncientKRF.Soliton.Newton
set_option maxHeartbeats 650000

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {s : ℕ → ℝ}


def variation (s : ℕ → ℝ) (d w : ι → ℝ) (k : ℕ) : ℝ :=
  (∑ i, w i * remove s (d i) k) / 2

def diagonal (s : ℕ → ℝ) (d w : ι → ℝ) (i : ι) : ℕ → ℝ
  | 0 => 0
  | k+1 => variation (remove s (d i)) d w k - w i * remove (remove s (d i)) (d i) k

theorem diagonal_step (s : ℕ → ℝ) (d w : ι → ℝ) (i : ι) (k : ℕ) :
    diagonal s d w i (k+1) =
      variation s d w k - w i * remove s (d i) k - d i * diagonal s d w i k := by
  cases k with
  | zero => simp [diagonal,variation,remove]
  | succ k =>
    have hh : variation (remove s (d i)) d w (k+1) =
        variation s d w (k+1) - d i * variation (remove s (d i)) d w k := by
      have he (j : ι) : w j * remove (remove s (d i)) (d j) (k+1) =
          w j * remove s (d j) (k+1) -
            d i * (w j * remove (remove s (d i)) (d j) k) := by
        rw [remove_commute s (d i) (d j) (k+1),remove_succ (remove s (d j)) (d i),
          remove_commute s (d j) (d i) k]
        ring
      unfold variation
      simp_rw [he]
      rw [sum_sub_distrib,← mul_sum]
      ring
    rw [diagonal,hh,diagonal,remove_succ (remove s (d i)) (d i)]
    ring

theorem variation_rule (h : TraceLaw d s) (w : ι → ℝ) (k : ℕ) :
    ∑ i, (w i * remove s (d i) k + d i * diagonal s d w i k) =
      2*((k:ℝ)+1)*variation s d w k := by
  rw [sum_add_distrib]
  cases k with
  | zero =>
    simp only [diagonal,mul_zero,sum_const_zero,add_zero,variation,Nat.cast_zero]
    ring
  | succ k =>
    have hf : ∑ i, d i * variation (remove s (d i)) d w k =
        ∑ j, w j * (∑ i, d i * remove (remove s (d j)) (d i) k) / 2 := by
      unfold variation
      simp_rw [div_eq_mul_inv,mul_sum,sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      rw [remove_commute]
      ring
    simp only [diagonal,mul_sub,sum_sub_distrib,hf]
    rw [← sum_sub_distrib]
    have hg (j : ι) : w j * (∑ i, d i * remove (remove s (d j)) (d i) k) / 2 -
        d j * (w j * remove (remove s (d j)) (d j) k) =
          ((k:ℝ)+1) * (w j * remove s (d j) (k+1)) := by
      linear_combination (w j/2) * remove_trace h (d j) k
    simp_rw [hg]
    rw [← mul_sum,variation,Nat.cast_succ]
    ring

end AncientKRF.Soliton.Newton
end
