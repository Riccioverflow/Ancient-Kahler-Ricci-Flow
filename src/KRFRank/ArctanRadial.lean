import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Smooth extension of the radial factor for stereographic coordinates -/
noncomputable section
open Filter FormalMultilinearSeries
open scoped ENNReal NNReal Topology ContDiff
namespace AncientKRF.TwoPlanes

def atanCoeffs (n : ℕ) : ℝ := (-1 : ℝ)^n / ((2*n+1 : ℕ) : ℝ)

def radialAtan (z : ℂ) : ℝ :=
  if z = 0 then 1 else Real.arctan (‖z‖/2) / (‖z‖/2)

theorem atanSeries_smooth : ContDiffAt ℝ ∞ (ofScalarsSum atanCoeffs : ℝ → ℝ) 0 := by
  let p := ofScalars ℝ atanCoeffs
  have hl : (1 : ℝ≥0∞) ≤ p.radius := by
    rw [← ENNReal.coe_one]
    apply p.le_radius_of_bound 1
    intro n
    simp only [p,ofScalars_norm,atanCoeffs,norm_div,norm_pow,norm_neg,norm_one,one_pow,
      NNReal.coe_one,mul_one,Real.norm_natCast]
    exact (div_le_iff₀ (by positivity)).mpr (by simp)
  exact (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hl)).analyticAt.contDiffAt

theorem atanSeries_value {x : ℝ} (hx : ‖x‖ < 1) (hn : x ≠ 0) :
    ofScalarsSum atanCoeffs (x^2) = Real.arctan x / x := by
  rw [ofScalars_sum_eq,← ((Real.hasSum_arctan hx).div_const x).tsum_eq]
  apply tsum_congr
  intro n
  rw [smul_eq_mul,atanCoeffs,pow_add,pow_one,pow_mul]
  field_simp

theorem radialAtan_zero : radialAtan 0 = 1 := by simp [radialAtan]

theorem radialAtan_smooth_origin : ContDiffAt ℝ ∞ radialAtan 0 := by
  let f := fun z : ℂ => ‖z‖^2 / 4
  have hf : ContDiff ℝ ∞ f := (contDiff_norm_sq ℝ).div_const _
  have hz : f 0 = 0 := by simp [f]
  have hc : ContDiffAt ℝ ∞ (ofScalarsSum atanCoeffs : ℝ → ℝ) (f 0) := by
    rw [hz]
    exact atanSeries_smooth
  have hs := hc.comp (0:ℂ) hf.contDiffAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show (0:ℝ) < 2 by norm_num)] with z h
  by_cases hn : z = 0
  · subst z
    simp [radialAtan_zero,hz,atanCoeffs,ofScalarsSum_zero]
  rw [radialAtan,ite_eq_right hn,Function.comp_apply,show f z = (‖z‖/2)^2 by unfold f; ring]
  symm
  apply atanSeries_value
  · rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [Metric.mem_ball,dist_zero_right] at h
    linarith
  exact div_ne_zero (norm_ne_zero_iff.mpr hn) (by norm_num)

theorem radialAtan_smooth : ContDiff ℝ ∞ radialAtan := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    exact radialAtan_smooth_origin
  have h : ContDiffAt ℝ ∞ (fun u : ℂ => ‖u‖/2) z :=
    (contDiffAt_id.norm ℝ hz).div_const _
  refine (h.arctan.div h (div_ne_zero (norm_ne_zero_iff.mpr hz) (by norm_num))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hz] with w hw
  simp only [radialAtan,ite_eq_right hw,Pi.div_apply]

end AncientKRF.TwoPlanes
end
