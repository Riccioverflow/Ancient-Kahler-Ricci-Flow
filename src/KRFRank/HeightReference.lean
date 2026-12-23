import KRFRank.HeightShort

/-! # A single critical reference controls all terms of the derivative cocycle -/
noncomputable section
open Set Filter Function
open scoped Topology

namespace AncientKRF.Soliton.Band
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X]

variable {r δ : ℝ} {i j n : ℕ} {u : ℕ → ℝ}


variable {Y : Type*} [PseudoMetricSpace Y] {z : ℕ → Y} {a B : ℝ}

theorem projected_distance {S : Set Y} (hr : 0 < r) (hr' : r < 1)
    (ha : 0 < a) (hb : 1 ≤ B) (hn : 0 < n)
    (h : ∀ j < n, -u (j+1) ≤ r^2 * (-u j) ∧ u j ≤ r^2 * u (j+1))
    (hl : -u 0 ≤ (a*(1-r))^2) (hu : u n ≤ (a*(1-r))^2)
    (hd : ∀ i < n, ∃ q ∈ S, dist (z i) q ^ 2 ≤ B^2 * (u (i+1)-u i) ∧
      dist (z i) (z (i+1)) ≤ B * dist (z i) q) :
    ∃ q ∈ S, ∀ i < n, dist (z i) q ≤ (3 * B^2 * a) * weight r n i := by
  have hB := one_pos.trans_le hb
  have h₁ (i : ℕ) (hi : i < n) :
      ∃ q ∈ S, dist (z i) q ≤ B * (a * (clock r n (i+1) - clock r n i)) ∧
        dist (z i) (z (i+1)) ≤ B * dist (z i) q := by
    obtain ⟨q,hq,hq',he⟩ := hd i hi
    refine ⟨q,hq,?_,he⟩
    rw [clock_step r hi,← mul_assoc a]
    have hw := weight_pos hr n i
    have hp := sub_pos.mpr hr'
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact hq'.trans (mul_le_mul_of_nonneg_left (increment hr h hl hu hi) (sq_nonneg _))
  have ht : Short z r (B^2*a) n := by
    intro i hi
    obtain ⟨_,_,h₁,h₂⟩ := h₁ i hi
    exact (h₂.trans (mul_le_mul_of_nonneg_left h₁ hB.le)).trans_eq (by ring)
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image (Finset.range n) (weight r n)
    (Finset.nonempty_range_iff.mpr hn.ne')
  have hj' := Finset.mem_range.mp hj
  obtain ⟨q,hq,he,_⟩ := h₁ j hj'
  have hq' : dist (z j) q ≤ B^2 * a * weight r n j := by
    rw [clock_step r hj'] at he
    have hp := weight_pos hr n j
    have hl : B ≤ B^2 := by nlinarith only [hb]
    linarith only [he,mul_le_mul_of_nonneg_right hl (mul_pos ha hp).le,
      show 0 ≤ B*a*r*weight r n j by positivity]
  refine ⟨q,hq,fun i hi => (dist_triangle _ (z j) _).trans ?_⟩
  have hc : 0 ≤ B^2*a := by positivity
  have hm := mul_le_mul_of_nonneg_left (hmin i (Finset.mem_range.mpr hi)) hc
  linarith only [ht.between hr hr' hc hi hj',hq',hm]


end AncientKRF.Soliton.Band
end
