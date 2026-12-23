import KRFBarrier.Weights

/-! # A scalar height constant near the center, with quartic upper supports. -/
noncomputable section
namespace AncientKRF.Harnack.Height
open Set Filter
open scoped Topology

def profile (u : ℝ) := 1 + (max (u-1) 0)^4

theorem profile_cont : Continuous profile := by unfold profile; fun_prop

theorem one_le (u : ℝ) : 1 ≤ profile u := le_add_of_nonneg_right (by positivity)

theorem flat {u : ℝ} (hu : u ≤ 1) : profile u = 1 := by
  rw [profile,max_eq_right (by linarith : u-1 ≤ 0)]
  norm_num

theorem high {u : ℝ} (hu : 1 ≤ u) : profile u = 1 + (u-1)^4 := by
  rw [profile,max_eq_left (by linarith : 0 ≤ u-1)]

theorem dominates {u v : ℝ} (h : u ≤ v) : profile u ≤ 1 + (v-1)^4 := by
  rcases le_total u 1 with h'|h'
  · rw [flat h']; exact le_add_of_nonneg_right (by positivity)
  rw [high h']
  exact add_le_add le_rfl (pow_le_pow_left₀ (by linarith) (by linarith) _)

theorem controls (u : ℝ) : u ≤ profile u + 1 := by
  rcases le_total u 2 with h|h
  · linarith [one_le u]
  rw [high (by linarith : 1 ≤ u)]
  have j := pow_le_pow_right₀ (by linarith : 1 ≤ u-1) (show 1 ≤ (4:ℕ) by decide)
  linarith

theorem small_pow {u : ℝ} (hu : 1 ≤ u) (i : ℕ) (hi : i ≤ 4) :
    (u-1)^i ≤ profile u := by
  rcases le_total (u-1) 1 with h|h
  · exact (pow_le_one₀ (by linarith : 0 ≤ u-1) h).trans (one_le _)
  rw [high hu]
  exact (pow_le_pow_right₀ h hi).trans (le_add_of_nonneg_left zero_le_one)

def cost (D A : ℝ) := 4 * A + 12 * D^2

theorem cost_nn (D : ℝ) {A : ℝ} (h : 0 ≤ A) : 0 ≤ cost D A := by
  unfold cost; positivity

theorem profile_lower {D A u r q : ℝ} (ha : 0 ≤ A) (hu : 1 ≤ u)
    (hr : -A ≤ r) (hq : q ≤ D^2) :
    -cost D A * profile u ≤ 4*(u-1)^3*r - 12*(u-1)^2*q := by
  have h0 : 0 ≤ u-1 := by linarith
  have hr' := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4*(u-1)^3)
  have hq' := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 12*(u-1)^2)
  have h3 := mul_le_mul_of_nonneg_right (small_pow hu 3 (by decide)) ha
  have h2 := mul_le_mul_of_nonneg_right (small_pow hu 2 (by decide)) (sq_nonneg D)
  unfold cost
  linarith only [hr',hq',h3,h2]

def distanceCost (n Λ D : ℝ) := D * (2 * n * D + Real.sqrt ((n-1)*Λ))

theorem distanceCost_nn {n Λ D : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ D) : 0 ≤ distanceCost n Λ D := by
  unfold distanceCost; positivity

theorem distance_bound {n Λ D E r : ℝ} (hn : 0 ≤ n) (he : 0 < E) (hed : E ≤ D)
    (hu : 1 ≤ E*r) :
    -distanceCost n Λ D ≤ -E * (2*(n-1)/r + Real.sqrt ((n-1)*Λ)) := by
  have h0 : 0 < r := pos_of_mul_pos_right (by linarith : 0 < E*r) he.le
  have hi : 1/r ≤ D := (div_le_iff₀ h0).mpr
    (hu.trans (mul_le_mul_of_nonneg_right hed h0.le))
  have hb : 2 * (n-1) / r ≤ 2 * n * D := by
    calc
      _ ≤ 2*n/r := div_le_div_of_nonneg_right (by linarith) h0.le
      _ = 2*n*(1/r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  have hd := he.trans_le hed
  rw [distanceCost,neg_mul,neg_le_neg_iff]
  exact (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) he.le).trans
    (mul_le_mul_of_nonneg_right hed (by positivity))

end AncientKRF.Harnack.Height
