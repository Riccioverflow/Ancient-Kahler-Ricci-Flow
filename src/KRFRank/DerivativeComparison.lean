import KRFRank.SupportSlope

/-! # A first variation estimate from finitely many stationary coefficients -/
noncomputable section
open Filter Set Asymptotics
open scoped Topology
namespace AncientKRF.TwoPlanes

theorem derivative_comparison {ι : Type*} [Fintype ι] {f h : ℝ → ℝ} {s : ℝ} {A : Set ℝ}
    (B : ι → ι → ℝ → ℝ) (he : f s = h s) (hh : HasDerivAt h 0 s)
    (hB : ∀ i j, HasDerivAt (B i j) 0 s)
    (hle : ∀ t ∈ A, |h t - f t| ≤ ∑ i, ∑ j, |B i j t - B i j s|) :
    HasDerivWithinAt f 0 A s := by
  have hb (i j) : (fun t => |B i j t - B i j s|) =o[𝓝 s] fun t => t-s := by
    rw [isLittleO_iff]
    have h₁ := (hB i j).isLittleO
    simp only [smul_zero,sub_zero,isLittleO_iff,Real.norm_eq_abs] at h₁
    simpa only [Real.norm_eq_abs,abs_abs] using h₁
  have ht : (fun t => ∑ i, ∑ j, |B i j t - B i j s|) =o[𝓝 s] fun t => t-s :=
    IsLittleO.fun_sum fun i _ => IsLittleO.fun_sum fun j _ => hb i j
  have ho : (fun t => h t - f t) =O[𝓝[A] s] fun t => ∑ i, ∑ j, |B i j t - B i j s| := by
    refine IsBigO.of_bound' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact (hle t ht').trans (le_abs_self _)
  have h₀ := hh.isLittleO
  simp only [smul_zero,sub_zero] at h₀
  rw [hasDerivWithinAt_iff_isLittleO]
  simp only [smul_zero,sub_zero,he]
  refine ((h₀.mono nhdsWithin_le_nhds).sub
    (ho.trans_isLittleO (ht.mono nhdsWithin_le_nhds))).congr_left ?_
  intro t
  change h t - h s - (h t - f t) = f t - h s
  ring

end AncientKRF.TwoPlanes
end
