import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # Radial comparison with a bounded potential derivative -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF.Paper
set_option maxHeartbeats 800000

/-- Moving the lower endpoint away from the origin avoids prescribing
any asymptotics for the singular mean curvature there. -/
theorem mean_from_slope {m : ℝ → ℝ} {b d : ℝ}
    (h : ∀ t ∈ Ioo 0 b, ∃ w : ℝ, HasDerivAt m w t ∧
      ∀ s ≥ (0:ℝ), 2*s*m t + s^2*w ≤ d)
    {t : ℝ} (ht : t ∈ Ioo 0 b) : m t ≤ d / t := by
  have he (a : ℝ) (ha : 0 < a) (hat : a ≤ t) :
      (t-a)^2 * m t - d*(t-a) ≤ 0 := by
    let F := fun r => (r-a)^2*m r - d*(r-a)
    have hd (r : ℝ) (hr : r ∈ Icc a t) : ∃ v ≤ (0 : ℝ), HasDerivAt F v r := by
      obtain ⟨w,hw,hle⟩ := h r ⟨ha.trans_le hr.1,hr.2.trans_lt ht.2⟩
      have hr' := (hasDerivAt_id' r).sub_const a
      have hv := (((hr'.pow 2).mul hw).sub (hr'.const_mul d))
      refine ⟨_,?_,hv⟩
      norm_num
      linarith only [hle (r-a) (sub_nonneg.mpr hr.1)]
    have hm : AntitoneOn F (Icc a t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a t)
      · exact fun r hr => (hd r hr).choose_spec.2.continuousAt.continuousWithinAt
      · exact fun r hr => (hd r (interior_subset hr)).choose_spec.2.differentiableAt.differentiableWithinAt
      · intro r hr
        obtain ⟨v,hv,hv'⟩ := hd r (interior_subset hr)
        rwa [hv'.deriv]
    simpa only [F,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,mul_zero] using
      hm (left_mem_Icc.mpr hat) (right_mem_Icc.mpr hat) hat
  have hl : Tendsto (fun a => (t-a)^2 * m t - d*(t-a)) (𝓝[>] (0:ℝ))
      (𝓝 ((t-0)^2 * m t - d*(t-0))) := by
    exact (show Continuous (fun a => (t-a)^2 * m t - d*(t-a)) by fun_prop).continuousWithinAt
  have h0 : (t-0)^2 * m t - d*(t-0) ≤ 0 := by
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.1)]
      with a ha ha' using he a ha (le_of_lt ha')
  rw [le_div_iff₀ ht.1]
  apply le_of_mul_le_mul_right _ ht.1
  linarith only [h0]

theorem ratio_bound {R m : ℝ → ℝ} {b K D : ℝ}
    (h : ∀ t ∈ Ioo 0 b, HasDerivAt R (R t * m t) t ∧ 0 ≤ R t ∧ m t ≤ K)
    (h0 : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 D))
    {t : ℝ} (ht : t ∈ Ioo 0 b) : R t ≤ D * Real.exp (K*t) := by
  let F := fun r => R r * Real.exp (-(K*r))
  have hd (r : ℝ) (hr : r ∈ Ioo 0 b) : ∃ v ≤ (0 : ℝ), HasDerivAt F v r := by
    obtain ⟨hd,hr',hm⟩ := h r hr
    have hv := hd.mul (((hasDerivAt_id' r).const_mul K).neg.exp)
    refine ⟨_,?_,hv⟩
    simp only [Pi.neg_apply]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hr')
        (Real.exp_pos (-(K*r))).le]
  have hm : AntitoneOn F (Ioo 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 b)
    · exact fun r hr => (hd r hr).choose_spec.2.continuousAt.continuousWithinAt
    · exact fun r hr => (hd r (interior_subset hr)).choose_spec.2.differentiableAt.differentiableWithinAt
    · intro r hr
      obtain ⟨v,hv,hv'⟩ := hd r (interior_subset hr)
      rwa [hv'.deriv]
  have hF : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 D) := by
    have hlim : Tendsto (fun r => Real.exp (-(K*r))) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      have hc : Continuous (fun r => Real.exp (-(K*r))) := by fun_prop
      simpa only [mul_zero,neg_zero,Real.exp_zero] using
        (hc.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
    simpa only [mul_one] using h0.mul hlim
  have hg : F t ≤ D := by
    apply ge_of_tendsto hF
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.1)]
      with a ha ha' using hm ⟨ha,lt_trans ha' ht.2⟩ ht (le_of_lt ha')
  unfold F at hg
  rw [Real.exp_neg,← div_eq_mul_inv] at hg
  exact (div_le_iff₀ (Real.exp_pos _)).mp hg

end AncientKRF.Paper
end
