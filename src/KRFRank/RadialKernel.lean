import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Rescaling the radial kernel in real dimension four -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace AncientKRF.Soliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

set_option maxHeartbeats 650000

def radial (ε : ℝ) (z : E) : ℝ := ε * ((‖z‖^2 + ε)⁻¹)^3

def radialMass : ℝ := ∫ z, radial 1 z ∂μ

theorem radial_int (hd : Module.finrank ℝ E = 4) : Integrable (radial 1) μ := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := μ) (r := 6) (by rw [hd]; norm_num)
  refine h.congr (Eventually.of_forall fun z => ?_)
  change (1 + ‖z‖^2) ^ (-(6:ℝ) / 2) = radial 1 z
  rw [show -(6:ℝ) / 2 = -((3:ℕ) : ℝ) by norm_num,Real.rpow_neg (by positivity),
    Real.rpow_natCast,radial,inv_pow,add_comm,one_mul]

theorem radialMass_pos (hd : Module.finrank ℝ E = 4) : 0 < radialMass μ := by
  apply integral_pos_of_integrable_nonneg_ne_zero (x := (0:E)) _ (radial_int μ hd)
  · intro z
    unfold radial
    positivity
  · simp [radial]
  unfold radial
  fun_prop (disch := intro x; positivity)

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem radial_scale {ε : ℝ} (hε : 0 < ε) (z : E) :
    Real.sqrt ε ^ 4 * radial ε (Real.sqrt ε • z) = radial 1 z := by
  rw [radial,radial,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt hε.le,show Real.sqrt ε ^ 4 = ε^2 by
      rw [show 4 = 2 * 2 from rfl,pow_mul,Real.sq_sqrt hε.le]]
  have hz : ε * ‖z‖^2 + ε ≠ 0 := by positivity
  field_simp

theorem radial_change (hd : Module.finrank ℝ E = 4) {ε : ℝ} (hε : 0 < ε) (u : E → ℝ) :
    (∫ z, radial ε z * u z ∂μ) =
    ∫ z, radial 1 z * u (Real.sqrt ε • z) ∂μ := by
  have he (z : E) : radial 1 z * u (Real.sqrt ε • z) =
      Real.sqrt ε ^ 4 * (radial ε (Real.sqrt ε • z) * u (Real.sqrt ε • z)) := by
    rw [← mul_assoc,radial_scale hε]
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg μ
    (fun z => radial ε z * u z) _ (hR := Real.sqrt_nonneg ε),hd,smul_eq_mul,
    mul_inv_cancel_left₀ (pow_ne_zero _ (Real.sqrt_pos.mpr hε).ne')]

end AncientKRF.Soliton
end
