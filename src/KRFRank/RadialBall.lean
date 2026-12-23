import KRFRank.EvenKernel
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The radial mass equals the measure of the unit ball -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace AncientKRF.Soliton.Localization
set_option maxHeartbeats 800000
variable {m : ℕ}

theorem radial_primitive (hm : 0 < m) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t^2 / (t^2 + 1))^m)
      ((2*(m:ℝ)) * (x^(2*m-1)*((x^2+1)⁻¹)^(m+1))) x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hd : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    simpa using! (hasDerivAt_id' x).pow 2
  have he := (hd.div (hd.add_const 1) (by positivity)).pow (k+1)
  refine he.congr_deriv ?_
  simp only [Pi.div_apply,Nat.add_sub_cancel,Nat.cast_succ,
    show 2*(k+1)-1 = 2*k+1 by omega]
  rw [pow_succ x (2*k),pow_mul,div_pow,inv_pow,pow_succ _ k.succ,pow_succ _ k]
  field_simp
  ring

theorem radial_integral (hm : 0 < m) :
    (2*(m:ℝ)) * (∫ x in Ioi (0:ℝ), x^(2*m-1)*((x^2+1)⁻¹)^(m+1)) = 1 := by
  have hl : Tendsto (fun x : ℝ => (x^2 / (x^2 + 1))^m) atTop (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => (x^2 + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
        (tendsto_pow_atTop (by decide : 2 ≠ 0)))
    have he : (fun x : ℝ => x^2 / (x^2 + 1)) = (fun x => 1 - (x^2 + 1)⁻¹) := by
      funext x
      field_simp
      ring
    rw [show (fun x : ℝ => (x^2 / (x^2 + 1))^m) = (fun x : ℝ => (1 - (x^2+1)⁻¹)^m) by funext x; rw [congrFun he x]]
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.sub h).pow m
  rw [← integral_const_mul]
  have ht := integral_Ioi_of_hasDerivAt_of_nonneg (radial_primitive hm 0).continuousAt.continuousWithinAt
    (fun x _ => radial_primitive hm x) (fun x hx => by
      have : (0:ℝ) < x := hx
      positivity) hl
  simpa [zero_pow hm.ne'] using ht

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem radial_ball [Nontrivial E] (hd : Module.finrank ℝ E = 2*m) (hm : 0 < m) :
    radialMass μ m = μ.real (Metric.ball 0 1) := by
  unfold radialMass radial
  simp only [one_mul]
  rw [integral_fun_norm_addHaar μ (fun x => ((x^2+1)⁻¹)^(m+1)),hd,nsmul_eq_mul,smul_eq_mul]
  simp only [smul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_left_comm,radial_integral hm,mul_one]

end AncientKRF.Soliton.Localization
end
