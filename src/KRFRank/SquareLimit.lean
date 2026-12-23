import KRFRank.SquareRest

/-! # Pointwise limit of smooth functions at a one-sided quadratic cutoff -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace AncientKRF.Soliton.Newton
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {ε : ℝ}

theorem radius_limit (u : ℝ) : Tendsto (fun ε => radius ε u) (𝓝[>] 0) (𝓝 |u|) := by
  have h₀ : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  rw [← Real.sqrt_sq_eq_abs]
  have ht := h₀.const_add (u^2)
  rw [add_zero] at ht
  exact ht.sqrt

theorem squareRest_limit {v : ℝ} (hv : v ≤ 0) (u : ℝ) :
    Tendsto (fun ε => squareRest ε v u) (𝓝[>] 0) (𝓝 (2*(max u 0)^2)) := by
  have hv' : Tendsto (fun ε => v^2 / radius ε v) (𝓝[>] 0) (𝓝 |v|) := by
    rcases hv.eq_or_lt with h|h
    · simp [h]
    have ht := (tendsto_const_nhds (x := v^2)).div (radius_limit v) (abs_pos.mpr h.ne).ne'
    have he : v^2 / |v| = |v| := (div_eq_iff (abs_pos.mpr h.ne).ne').mpr
      (by rw [← sq,sq_abs])
    rwa [he] at ht
  have ht := ((((radius_limit u).const_mul u).const_add ((u-v)^2)).sub
    ((radius_limit v).const_mul v)).sub (((radius_limit v).add hv').const_mul (u-v))
  have he : (u-v)^2 + u*|u| - v*|v| - (u-v)*(|v|+|v|) = 2*(max u 0)^2 := by
    rw [abs_of_nonpos hv]
    rcases le_total 0 u with hu|hu
    · rw [abs_of_nonneg hu,max_eq_left hu]
      ring
    rw [abs_of_nonpos hu,max_eq_right hu]
    ring
  rw [he] at ht
  exact ht

end AncientKRF.Soliton.Newton
end
