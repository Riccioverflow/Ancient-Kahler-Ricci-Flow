import FullKRF.PicReaction

/-! # The Hamilton reaction at every null complex sectional plane -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

open Filter Topology
namespace Form
variable {R : Form ι} {z w : Vec ι}

def PositiveCone (R : Form ι) : Prop := ∀ z w, 0 ≤ R.sec z w

omit [Fintype ι] in
theorem mixed_at_zero (h : R.PositiveCone) (he : R.sec z w = 0)
    (a b : Vec ι) : 0 ≤ (R.mixed z w a b).re := by
  let f := R.varying z w a b
  let D := fun t : ℝ => (R.mixed z w a b).re + t^2 * R.sec a b
  have hp (s : ℂ) : 0 ≤ f s := h _ _
  have hl (t : ℝ) (ht : 0 < t) : 0 ≤ D t := by
    have hh := R.phase z w a b t
    dsimp only at hh
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*t^2 by positivity)
    unfold D
    unfold f at hp
    linear_combination hp t + hp (-t) + hp (Complex.I*t) + hp (-(Complex.I*t)) + hh + 4 * he
  have h₀ : 0 ≤ D 0 := ge_of_tendsto
    (show ContinuousWithinAt D (Set.Ioi 0) 0 from
      (show Continuous D by unfold D; fun_prop).continuousWithinAt)
    (eventually_mem_nhdsWithin.mono (fun _ ht => hl _ ht))
  simpa [D] using h₀

variable [DecidableEq ι]
theorem reaction_at_zero (h : R.PositiveCone) (he : R.sec z w = 0) :
    R.square z w ≤ R.reaction z w := by
  have hs := R.sharp_of_mixed z w (fun a b _ _ _ => mixed_at_zero h he a b)
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hs)

theorem reaction_at_zero_nonneg (h : R.PositiveCone) (he : R.sec z w = 0) :
    0 ≤ R.reaction z w :=
  le_trans (by unfold square; positivity) (reaction_at_zero h he)

theorem null_row (h : R.PositiveCone) (he : R.sec z w = 0) (hq : R.reaction z w ≤ 0)
    (a b : Vec ι) : R.eval (star z) (star w) a b = 0 := by
  have hh := (reaction_at_zero h he).trans hq
  have hz : ∀ i j, R.eval (star z) (star w) (unit i) (unit j) = 0 := by
    intro i j
    have hi := Finset.single_le_sum
      (f := fun i => ∑ j, ‖R.eval (star z) (star w) (unit i) (unit j)‖^2)
      (fun _ _ => by positivity) (Finset.mem_univ i)
    have hj := Finset.single_le_sum
      (f := fun j => ‖R.eval (star z) (star w) (unit i) (unit j)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((hj.trans (hi.trans hh)).antisymm (sq_nonneg _)))
  rw [← R.row₄]
  apply Finset.sum_eq_zero
  intro i _
  rw [R.skew' (star z) (star w) a,← R.row₄]
  simp [hz]

end Form

end AncientKRF.Paper.Isotropic
end
