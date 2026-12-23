import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Selecting a parabolic curvature scale by maximizing a spatial and temporal cutoff -/
noncomputable section
namespace AncientKRF.Paper
open Set Metric
set_option maxHeartbeats 700000

variable {X : Type*} [MetricSpace X] [ProperSpace X] {p : X} {ρ K : ℝ} {R : X → ℝ}

/-- Only continuity on one closed ball is used. In the application the metric
is the max of the time distance and the distance on the terminal slice. -/
theorem select_ball (hρ : 0 < ρ) (hK : 0 < K)
    (hc : ContinuousOn R (closedBall p ρ))
    (hp : (ρ + 2*K)^2 < ρ^2 * R p) :
    ∃ q ∈ closedBall p ρ, 1 < R q ∧
      ∀ w, Real.sqrt (R q) * dist w q ≤ K → dist w p < ρ ∧ R w ≤ 4 * R q := by
  let D := fun x => ρ - dist x p
  let A := fun x => (D x)^2 * R x
  have H : ContinuousOn A (closedBall p ρ) :=
    ((continuous_const.sub (continuous_id.dist continuous_const)).pow 2).continuousOn.mul hc
  have hmem : p ∈ closedBall p ρ := mem_closedBall_self hρ.le
  obtain ⟨q,hq,hmax⟩ := (isCompact_closedBall p ρ).exists_isMaxOn ⟨p,hmem⟩ H
  have hhi : (ρ + 2*K)^2 < D q ^ 2 * R q := by
    have hs := hmax hmem
    change D p ^ 2 * R p ≤ D q ^ 2 * R q at hs
    rw [show D p = ρ by simp [D]] at hs
    exact hp.trans_le hs
  have hd : 0 ≤ D q := sub_nonneg.mpr (mem_closedBall.mp hq)
  have hd' : D q ≤ ρ := sub_le_self _ dist_nonneg
  have hQ : 1 < R q := by
    by_contra! h
    have hh := mul_le_of_le_one_right (sq_nonneg (D q)) h
    exact (not_le_of_gt hhi) (hh.trans (pow_le_pow_left₀ hd (by linarith) 2))
  have hp' : 0 < R q := zero_lt_one.trans hQ
  have hq' := Real.sqrt_pos.mpr hp'
  have hv : ρ + 2*K < Real.sqrt (R q) * D q := by
    apply lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hq'.le hd)
    rw [mul_pow,Real.sq_sqrt hp'.le,mul_comm (R q)]
    exact hhi
  have hdq : 0 < D q := lt_of_le_of_ne hd (by intro hz; rw [← hz,mul_zero] at hv; linarith)
  refine ⟨q,hq,hQ,fun w hw => ?_⟩
  have hw' : 2 * dist w q < D q := by
    apply lt_of_mul_lt_mul_left _ hq'.le
    linarith only [hw,hv,hρ]
  have he : D q < 2 * D w := by
    unfold D at hw' ⊢
    linarith only [hw',dist_triangle w q p]
  have hwρ : dist w p < ρ := sub_pos.mp (show 0 < D w by linarith)
  refine ⟨hwρ,?_⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < D w by linarith))
  have hmax' : D w ^ 2 * R w ≤ D q ^ 2 * R q := hmax (mem_closedBall.mpr hwρ.le)
  exact hmax'.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hd he.le 2) hp'.le).trans_eq (by ring))

end AncientKRF.Paper
end
