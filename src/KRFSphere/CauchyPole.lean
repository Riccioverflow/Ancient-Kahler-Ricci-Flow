import KRFSphere.Infinity

/-! # Removing the apparent singularity in the second chart -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : ℂ → F}

def invChart (w : ℂ) : ℂ := 4/w

theorem invChart_ne {w : ℂ} (hw : w ≠ 0) : invChart w ≠ 0 :=
  div_ne_zero (by norm_num) hw

theorem invChart_invChart {w : ℂ} (hw : w ≠ 0) : invChart (invChart w) = w := by
  unfold invChart
  field_simp

theorem invChart_large {R : ℝ} (hr : 0 < R) {w : ℂ} (hw : w ≠ 0)
    (h : w ∈ ball (0:ℂ) (4/R)) : R ≤ ‖invChart w‖ := by
  rw [mem_ball_zero_iff,lt_div_iff₀ hr] at h
  rw [invChart,norm_div,le_div_iff₀ (norm_pos_iff.mpr hw),mul_comm]
  simpa using h.le

theorem invChart_hasDeriv {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt invChart (-(4 / z^2)) z := by
  unfold invChart
  simpa only [div_eq_mul_inv,mul_neg] using (hasDerivAt_inv hz).const_mul (4:ℂ)

theorem invChart_smooth {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ invChart z := by
  have h : ContDiffAt ℂ ∞ (fun w : ℂ => 4 / w) z := contDiffAt_const.div contDiffAt_id hz
  exact h.restrict_scalars ℝ

theorem extend_solve (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ g : ℂ → F, ContDiff ℝ ∞ g ∧ DifferentiableAt ℂ g 0 ∧
      ∀ z, z ≠ 0 → g z = solve f (invChart z) := by
  obtain ⟨R,hR,C,h⟩ := exterior_solve hf hc
  let s := ball (0:ℂ) (4/R)
  let v := solve f ∘ invChart
  have hs : s ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ (by positivity)
  have hd : DifferentiableOn ℂ v (s \ {0}) := by
    intro z hz
    have hn : z ≠ 0 := hz.2
    exact ((h _ (invChart_large hR hn hz.1)).1.comp z
      (invChart_hasDeriv hn).differentiableAt).differentiableWithinAt
  have hb : BddAbove (norm ∘ v '' (s \ {0})) := by
    refine ⟨C,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (h _ (invChart_large hR hz.2 hz.1)).2
  let g := Function.update v 0 (limUnder (𝓝[≠] (0:ℂ)) v)
  have hg : DifferentiableOn ℂ g s :=
    Complex.differentiableOn_update_limUnder_of_bddAbove hs hd hb
  have he (z : ℂ) (hz : z ≠ 0) : g z = solve f (invChart z) := Function.update_of_ne hz _ _
  refine ⟨g,?_,hg.differentiableAt hs,he⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    exact (hg.analyticAt hs).contDiffAt.restrict_scalars ℝ
  have hi : ContDiffAt ℝ ∞ invChart z := invChart_smooth hz
  exact ((smooth_solve hf hc).contDiffAt.comp z hi).congr_of_eventuallyEq
    ((eventually_ne_nhds hz).mono he)

end AncientKRF.Sphere.Dolbeault
end
