import KRFSphere.Cauchy
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # The Cauchy solution is bounded and holomorphic near infinity -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : ℂ → F}

omit [CompleteSpace F] in
theorem complex_iff {z : ℂ} (h : DifferentiableAt ℝ f z) :
    DifferentiableAt ℂ f z ↔ dbar f z = 0 := by
  rw [differentiableAt_complex_iff_differentiableAt_real, and_iff_right h, dbar,
    smul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  constructor
  · intro he
    rw [he,smul_smul,Complex.I_mul_I,neg_one_smul,add_neg_cancel]
  · intro he
    have ha := congrArg (fun v : F => Complex.I • v) he
    simp only [smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,smul_zero] at ha
    rw [← sub_eq_add_neg] at ha
    exact (sub_eq_zero.mp ha).symm

theorem exterior_solve (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ R > (0:ℝ), ∃ C : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      DifferentiableAt ℂ (solve f) z ∧ ‖solve f z‖ ≤ C := by
  obtain ⟨r,hr⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hs : Function.support f ⊆ closedBall (0:ℂ) r := subset_closure.trans hr
  refine ⟨|r| + 1,by positivity,Real.pi⁻¹ * ∫ w, ‖f w‖,fun z hz => ⟨?_,?_⟩⟩
  · rw [complex_iff ((smooth_solve hf hc).differentiable (by decide) z),dbar_solve hf hc]
    by_contra h
    have hm := mem_closedBall_zero_iff.mp (hs h)
    linarith [le_abs_self r]
  rw [solve_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply norm_integral_le_of_norm_le (hf.continuous.integrable_of_hasCompactSupport hc).norm
  filter_upwards with w
  by_cases hw : f w = 0
  · simp [hw]
  have h₁ : 1 ≤ ‖z - w‖ := by
    have hm := mem_closedBall_zero_iff.mp (hs hw)
    linarith [le_abs_self r,norm_sub_norm_le z w]
  rw [norm_smul,norm_inv]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h₁)

end AncientKRF.Sphere.Dolbeault
end
