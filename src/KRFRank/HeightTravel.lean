import KRFRank.HeightDecay
import Mathlib.Topology.MetricSpace.Basic

/-! # A telescoping distance estimate on an orbit segment -/
noncomputable section
open Set Filter Function
open scoped Topology

namespace AncientKRF.Soliton.Band
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X]

variable {r δ : ℝ} {i j n : ℕ} {u : ℕ → ℝ}


theorem weight_pos (hr : 0 < r) (n j : ℕ) : 0 < weight r n j :=
  add_pos (pow_pos hr _) (pow_pos hr _)

theorem clock_step (r : ℝ) (hi : i < n) :
    clock r n (i+1) - clock r n i = (1-r) * weight r n i := by
  unfold clock weight
  rw [show n-i = n-(i+1)+1 by omega,pow_succ r i,pow_succ r (n-(i+1))]
  ring

theorem clock_le_one (hr : 0 < r) (hr' : r < 1) (n i : ℕ) : clock r n i ≤ 1 :=
  (sub_le_self _ (pow_nonneg hr.le _)).trans (pow_le_one₀ hr.le hr'.le)

theorem clock_ge_neg_one (hr : 0 < r) (hr' : r < 1) (n i : ℕ) : -1 ≤ clock r n i := by
  unfold clock
  linarith only [pow_nonneg hr.le (n-i),pow_le_one₀ hr.le hr'.le (n := i)]

theorem clock_lower (hr : 0 < r) (n i : ℕ) : -weight r n i ≤ clock r n i := by
  unfold clock weight
  linarith only [pow_nonneg hr.le (n-i),pow_nonneg hr.le (n-(i+1))]

theorem clock_upper (hr : 0 < r) (hr' : r < 1) (hi : i < n) :
    clock r n i ≤ weight r n i := by
  unfold clock weight
  rw [show n-i = n-(i+1)+1 by omega,pow_succ]
  linarith only [mul_le_of_le_one_right (pow_nonneg hr.le (n-(i+1))) hr'.le,pow_nonneg hr.le i]

variable {Y : Type*} [PseudoMetricSpace Y] {p : ℕ → Y} {a : ℝ}

def Short (p : ℕ → Y) (r a : ℝ) (n : ℕ) : Prop :=
  ∀ i < n, dist (p i) (p (i+1)) ≤ a * (clock r n (i+1) - clock r n i)

theorem Short.dist_le (h : Short p r a n) (hij : i ≤ j) (hj : j ≤ n) :
    dist (p i) (p j) ≤ a * (clock r n j - clock r n i) := by
  induction j,hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    refine (dist_triangle _ (p j) _).trans ?_
    linarith only [ih (Nat.le_of_succ_le hj),h j hj]

theorem Short.diameter (h : Short p r a n) (hr : 0 < r) (hr' : r < 1) (ha : 0 ≤ a)
    (hi : i ≤ n) : dist (p 0) (p i) ≤ 2*a := by
  refine (h.dist_le (Nat.zero_le i) hi).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (clock_le_one hr hr' n i) ha,
    mul_le_mul_of_nonneg_left (clock_ge_neg_one hr hr' n 0) ha]

theorem Short.between (h : Short p r a n) (hr : 0 < r) (hr' : r < 1) (ha : 0 ≤ a)
    (hi : i < n) (hj : j < n) : dist (p i) (p j) ≤ a * (weight r n i + weight r n j) := by
  wlog hle : i ≤ j generalizing i j
  · rw [dist_comm,add_comm]
    exact this hj hi (le_of_not_ge hle)
  refine (h.dist_le hle hj.le).trans (mul_le_mul_of_nonneg_left ?_ ha)
  linarith only [clock_lower hr n i,clock_upper hr hr' hj]


end AncientKRF.Soliton.Band
end
