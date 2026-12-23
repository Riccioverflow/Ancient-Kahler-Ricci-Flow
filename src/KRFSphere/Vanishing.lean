import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A continuous nonnegative density detected by long variations -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace AncientKRF.Sphere.Ray

theorem weighted_vanishing {K : ℝ → ℝ} (hc : ∀ L : ℝ, ContinuousOn K (Icc 0 L))
    (hn : ∀ t, 0 ≤ t → 0 ≤ K t) {C : ℝ}
    (hb : ∀ L : ℝ, 0 < L → (∫ t in (0:ℝ)..L, (1-t/L)^2 * K t) ≤ C / L)
    (t : ℝ) (ht : 0 ≤ t) : K t = 0 := by
  let B := t + 1
  have hB : 0 < B := by unfold B; positivity
  by_contra h
  let F := fun s => K s / 4
  have hf : ContinuousOn F (Icc 0 B) := (hc B).div_const _
  have hp : 0 < ∫ s in (0:ℝ)..B, F s := by
    have h' := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hB (continuousOn_const (c := (0:ℝ))) hf
      (fun s hs => div_nonneg (hn s hs.1.le) (by norm_num))
      ⟨t,⟨ht,le_add_of_nonneg_right zero_le_one⟩,div_pos
        (lt_of_le_of_ne (hn t ht) (Ne.symm h)) (by norm_num)⟩
    simpa using h'
  have hlim : Tendsto (fun L : ℝ => C / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply hp.not_ge
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (2*B)] with L hL
  have hl : 0 < L := by linarith
  have hbl : B ≤ L := by linarith
  let G := fun s : ℝ => (1-s/L)^2 * K s
  have hg : ContinuousOn G (Icc 0 L) :=
    (Continuous.continuousOn (by fun_prop : Continuous (fun t : ℝ => (1-t/L)^2))).mul (hc L)
  calc
    _ ≤ ∫ s in (0:ℝ)..B, G s := by
      apply intervalIntegral.integral_mono_on hB.le (hf.intervalIntegrable_of_Icc hB.le)
        ((hg.mono (Icc_subset_Icc_right hbl)).intervalIntegrable_of_Icc hB.le)
      intro s hs
      have hm : s / L ≤ 1/2 := (div_le_iff₀ hl).mpr (by linarith [hs.2])
      have he : (1:ℝ)/4 ≤ (1-s/L)^2 := by nlinarith [sq_nonneg (1/2 - s/L)]
      unfold F G
      linarith only [mul_le_mul_of_nonneg_right he (hn s hs.1)]
    _ ≤ ∫ s in (0:ℝ)..L, G s := by
      apply intervalIntegral.integral_mono_interval le_rfl hB.le hbl _
        (hg.intervalIntegrable_of_Icc hl.le)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact mul_nonneg (sq_nonneg _) (hn s hs.1.le)
    _ ≤ _ := hb L hl

end AncientKRF.Sphere.Ray
end
