import KRFRank.ModeBound
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FieldSimp

/-! # Small cumulative errors in the derivative along a trapped orbit -/
noncomputable section
open Set Filter Function
open scoped Topology

namespace AncientKRF.Soliton.Band
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X]

variable {r δ : ℝ} {i j n : ℕ} {u : ℕ → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C B K a ε : ℝ} {L : E →L[ℝ] E} {w : ℕ → E}


/-- For each vector, pick one sufficiently large component of the dual
eigenbasis. Expanding components must vanish at the final vector. -/
def Tests (L : E →L[ℝ] E) (C : ℝ) (v : E) :=
  ∀ y : E, ∃ (α : E →ₗ[ℝ] ℝ) (μ : ℝ), 0 ≤ μ ∧
    ‖y‖ ≤ C * |α y| ∧ (∀ w, |α w| ≤ C * ‖w‖) ∧
    (∀ w, α (L w) = μ * α w) ∧ (1 < μ → α v = 0)

theorem recurrence (hr : 0 < r) (hr' : r < 1) (hc : 0 < C) (hε : 0 ≤ ε)
    (ht : 4*C^2 * ε ≤ 1) (h : Tests L C (w n))
    (he : ∀ j < n, ‖w (j+1) - L (w j)‖ ≤ ε * ‖w j‖ * (clock r n (j+1) - clock r n j)) :
    ‖w n‖ ≤ 2*C^2 * ‖w 0‖ := by
  refine scalar_growth (v := fun i => ‖w i‖) hr hr' hc hε ht (fun _ => norm_nonneg _) ?_
  intro i _
  obtain ⟨α,μ,hμ,hi,hbound,hα,hend⟩ := h (w i)
  refine ⟨α ∘ w,μ,hμ,hi,hbound _,hend,fun j hj => ?_⟩
  simp only [comp_apply,← hα,← map_sub]
  refine (hbound _).trans ((mul_le_mul_of_nonneg_left (he j hj) hc.le).trans_eq ?_)
  ring

theorem choose_scale (hr : r < 1) (hc : 0 < C) (hb : 0 < B) (hk : 0 < K) :
    ∃ a > (0:ℝ), 4*C^2 * (K*(3*B^2*a)/(1-r)) ≤ 1 := by
  have hp := sub_pos.mpr hr
  refine ⟨(1-r)/(12*C^2*K*B^2),by positivity,?_⟩
  apply le_of_eq
  field_simp
  ring

theorem derivative_control {z : ℕ → E} {A : E → E →L[ℝ] E} {q : E}
    (hr : 0 < r) (hr' : r < 1) (hc : 0 < C) (ha : 0 < a) (hk : 0 < K)
    (ht : 4*C^2 * (K*(3*B^2*a)/(1-r)) ≤ 1)
    (hd : ∀ j < n, dist (z j) q ≤ 3*B^2*a * weight r n j)
    (hl : ∀ j < n, ‖A (z j) - A q‖ ≤ K * dist (z j) q)
    (hw : ∀ j < n, w (j+1) = A (z j) (w j)) (h : Tests (A q) C (w n)) :
    ‖w n‖ ≤ 2*C^2 * ‖w 0‖ := by
  have hp := sub_pos.mpr hr'
  refine recurrence hr hr' hc (by positivity) ht h (fun j hj => ?_)
  rw [hw j hj,← sub_apply,clock_step _ hj]
  have he := (hl j hj).trans (mul_le_mul_of_nonneg_left (hd j hj) hk.le)
  refine ((A (z j) - A q).le_opNorm (w j)).trans
    ((mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq ?_)
  field_simp


end AncientKRF.Soliton.Band
end
