import KRFRank.HeightTravel
import Mathlib.Data.Finset.Max

/-! # Displacement and a common nearby reference point -/
noncomputable section
open Set Filter Function
open scoped Topology

namespace AncientKRF.Soliton.Band
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X]

variable {r δ : ℝ} {i j n : ℕ} {u : ℕ → ℝ}


variable {Y : Type*} [PseudoMetricSpace Y] {p : ℕ → Y} {a : ℝ}

theorem short_of_height (hr : 0 < r) (hr' : r < 1) (ha : 0 < a)
    (h : ∀ j < n, -u (j+1) ≤ r^2 * (-u j) ∧ u j ≤ r^2 * u (j+1))
    (hl : -u 0 ≤ (a*(1-r))^2) (hu : u n ≤ (a*(1-r))^2)
    (hd : ∀ i < n, dist (p i) (p (i+1)) ^ 2 ≤ u (i+1) - u i) :
    Short p r a n := by
  intro i hi
  have ht := (hd i hi).trans (increment hr h hl hu hi)
  rw [clock_step r hi,← mul_assoc]
  have hpos := weight_pos hr n i
  have hp := sub_pos.mpr hr'
  exact le_of_sq_le_sq ht (by positivity)

theorem Short.map {Z : Type*} [PseudoMetricSpace Z] {L : ℝ} {q : ℕ → Z}
    (h : Short p r a n) (hl : 0 ≤ L)
    (hd : ∀ i < n, dist (q i) (q (i+1)) ≤ L * dist (p i) (p (i+1))) :
    Short q r (L*a) n := by
  intro i hi
  rw [mul_assoc]
  exact (hd i hi).trans (mul_le_mul_of_nonneg_left (h i hi) hl)

theorem Short.reference {S : Set Y} {L : ℝ} (h : Short p r a n)
    (hr : 0 < r) (hr' : r < 1) (ha : 0 ≤ a) (hl : 0 ≤ L) (hn : 0 < n)
    (hp : ∀ j < n, ∃ q ∈ S, dist (p j) q ≤ L * dist (p j) (p (j+1))) :
    ∃ q ∈ S, ∀ i < n, dist (p i) q ≤ (2 + L) * a * weight r n i := by
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image (Finset.range n) (weight r n)
    (Finset.nonempty_range_iff.mpr hn.ne')
  have ht := Finset.mem_range.mp hj
  obtain ⟨q,hq,hd⟩ := hp j ht
  have he := h j ht
  rw [clock_step r ht] at he
  have hc : dist (p j) (p (j+1)) ≤ a * weight r n j := by
    refine he.trans (mul_le_mul_of_nonneg_left ?_ ha)
    exact mul_le_of_le_one_left (weight_pos hr _ _).le (by linarith only [hr])
  refine ⟨q,hq,fun i hi => (dist_triangle _ (p j) _).trans ?_⟩
  have hm := mul_le_mul_of_nonneg_left (hmin i (Finset.mem_range.mpr hi)) ha
  linarith only [h.between hr hr' ha hi ht,hd,hm,mul_le_mul_of_nonneg_left (hc.trans hm) hl]


end AncientKRF.Soliton.Band
end
