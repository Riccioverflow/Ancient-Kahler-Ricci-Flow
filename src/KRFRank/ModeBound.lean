import KRFRank.HeightReference

/-! # Two-sided estimates for scalar components of an approximate linear recurrence -/
noncomputable section
open Set Filter Function
open scoped Topology

namespace AncientKRF.Soliton.Band
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X]

variable {r δ : ℝ} {i j n : ℕ} {u : ℕ → ℝ}


variable {μ A : ℝ}

theorem scalar_mode (hr : 0 < r) (hr' : r < 1) (hA : 0 ≤ A) (hm : 0 ≤ μ)
    (he : ∀ j < n, |u (j+1) - μ*u j| ≤ A * (clock r n (j+1) - clock r n j))
    (hend : 1 < μ → u n = 0) (hi : i ≤ n) : |u i| ≤ |u 0| + 2*A := by
  have hc (j : ℕ) : -1 ≤ clock r n j := clock_ge_neg_one hr hr' n j
  have hd (j : ℕ) : clock r n j ≤ 1 := clock_le_one hr hr' n j
  rcases le_or_gt μ 1 with h|h
  · have hl : |u i| ≤ |u 0| + A * (clock r n i - clock r n 0) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have ht := abs_sub_abs_le_abs_sub (u (i+1)) (μ*u i)
        rw [abs_mul,abs_of_nonneg hm] at ht
        linarith only [ht,he i hi,ih (Nat.le_of_succ_le hi),
          mul_le_of_le_one_left (abs_nonneg (u i)) h]
    linarith only [hl,mul_le_mul_of_nonneg_left (hd i) hA,mul_le_mul_of_nonneg_left (hc 0) hA]
  have hu : |u i| ≤ A * (clock r n n - clock r n i) := by
    induction hi using Nat.decreasingInduction with
    | self => simp [hend h]
    | of_succ i hi ih =>
      have ht := abs_sub_abs_le_abs_sub (μ*u i) (u (i+1))
      rw [abs_mul,abs_of_nonneg hm,abs_sub_comm] at ht
      linarith only [ht,he i hi,ih,le_mul_of_one_le_left (abs_nonneg (u i)) h.le]
  linarith only [hu,mul_le_mul_of_nonneg_left (hd n) hA,
    mul_le_mul_of_nonneg_left (hc i) hA,abs_nonneg (u 0)]

theorem scalar_growth {v : ℕ → ℝ} {C ε : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hc : 0 < C) (hε : 0 ≤ ε)
    (hsmall : 4*C^2 * ε ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i ≤ n, ∃ (u : ℕ → ℝ) (μ : ℝ), 0 ≤ μ ∧
      v i ≤ C * |u i| ∧ |u 0| ≤ C * v 0 ∧ (1 < μ → u n = 0) ∧
      ∀ j < n, |u (j+1) - μ*u j| ≤ C * ε * v j * (clock r n (j+1) - clock r n j)) :
    v n ≤ 2*C^2 * v 0 := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.range (n+1)) v
    (Finset.nonempty_range_iff.mpr (by omega))
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hle (j : ℕ) (hj : j ≤ n) : v j ≤ v i := hm _ (Finset.mem_range.mpr (by omega))
  obtain ⟨u,μ,hμ,hi₁,hi₂,hend,he⟩ := h i hi'
  have ht : 0 ≤ C * ε := mul_nonneg hc.le hε
  have hu := scalar_mode (u := u) hr hr' (mul_nonneg ht (hv i)) hμ (n := n)
    (fun j hj => (he j hj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hle j hj.le) ht) (by
        rw [clock_step r hj]
        exact mul_nonneg (sub_nonneg.mpr hr'.le) (weight_pos hr _ _).le))) hend hi'
  linarith only [hle n le_rfl,hi₁,mul_le_mul_of_nonneg_left hu hc.le,
    mul_le_mul_of_nonneg_left hi₂ hc.le,mul_le_mul_of_nonneg_right hsmall (hv i)]


end AncientKRF.Soliton.Band
end
