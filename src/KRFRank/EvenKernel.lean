import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Rescaling the radial kernel in arbitrary even real dimension -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace AncientKRF.Soliton.Localization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

set_option maxHeartbeats 650000

variable {m : ℕ}

def radial (m : ℕ) (ε : ℝ) (z : E) : ℝ := ε * ((‖z‖^2 + ε)⁻¹)^(m+1)

def radialMass (m : ℕ) : ℝ := ∫ z, radial m 1 z ∂μ

theorem radial_int (hd : Module.finrank ℝ E = 2*m) : Integrable (radial m 1) μ := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := μ) (r := 2*((m:ℝ)+1)) (by rw [hd]; push_cast; linarith)
  refine h.congr (Eventually.of_forall fun z => ?_)
  change (1 + ‖z‖^2) ^ (-(2*((m:ℝ)+1)) / 2) = radial m 1 z
  rw [show -(2*((m:ℝ)+1)) / 2 = -((m+1:ℕ) : ℝ) by push_cast; ring,Real.rpow_neg (by positivity),
    Real.rpow_natCast,radial,inv_pow,add_comm,one_mul]

theorem radialMass_pos (hd : Module.finrank ℝ E = 2*m) : 0 < radialMass μ m := by
  apply integral_pos_of_integrable_nonneg_ne_zero (x := (0:E)) _ (radial_int μ hd)
  · intro z
    unfold radial
    positivity
  · simp [radial]
  unfold radial
  fun_prop (disch := intro x; positivity)

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem radial_scale {ε : ℝ} (hε : 0 < ε) (z : E) :
    Real.sqrt ε ^ (2*m) * radial m ε (Real.sqrt ε • z) = radial m 1 z := by
  rw [radial,radial,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt hε.le,pow_mul,Real.sq_sqrt hε.le,one_mul,← mul_add_one,← mul_assoc,inv_pow,
    mul_pow,← pow_succ,mul_inv,mul_inv_cancel_left₀ (pow_ne_zero _ hε.ne'),inv_pow]

theorem radial_change (hd : Module.finrank ℝ E = 2*m) {ε : ℝ} (hε : 0 < ε) (u : E → ℝ) :
    (∫ z, radial m ε z * u z ∂μ) =
    ∫ z, radial m 1 z * u (Real.sqrt ε • z) ∂μ := by
  have he (z : E) : radial m 1 z * u (Real.sqrt ε • z) =
      Real.sqrt ε ^ (2*m) * (radial m ε (Real.sqrt ε • z) * u (Real.sqrt ε • z)) := by
    rw [← mul_assoc,radial_scale hε]
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg μ
    (fun z => radial m ε z * u z) _ (hR := Real.sqrt_nonneg ε),hd,smul_eq_mul,
    mul_inv_cancel_left₀ (pow_ne_zero _ (Real.sqrt_pos.mpr hε).ne')]

end AncientKRF.Soliton.Localization
end
