import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # A weak Stokes identity with only first derivatives of the map -/
noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Convolution Topology
namespace AncientKRF.Sphere.Calculus
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℂ → E} {A : ℂ → E →L[ℝ] ℝ}

private theorem integral_apply₂ {C : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (hi : Integrable C volume) (a b : ℂ) :
    (∫ z, C z) a b = ∫ z, C z a b := by
  have h := (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) a).integrable_comp hi
  change Integrable (fun z => C z a) volume at h
  rw [ContinuousLinearMap.integral_apply hi a,ContinuousLinearMap.integral_apply h b]

/-- Differentiate each side of the convolution once. Symmetry of its second
derivative transfers the two differentiations between the factors. -/
theorem mixed (ha : ContDiff ℝ 1 A) (hA : HasCompactSupport A)
    (hf : ContDiff ℝ 1 f) (hF : HasCompactSupport f) (v w : ℂ) :
    (∫ z, fderiv ℝ A z v (fderiv ℝ f z w)) =
      ∫ z, fderiv ℝ A z w (fderiv ℝ f z v) := by
  let : (volume : Measure ℂ).IsNegInvariant :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := ℂ)).measurePreserving.map_eq⟩
  let g := fun z : ℂ => f (-z)
  have hg : ContDiff ℝ 1 g := hf.comp contDiff_id.neg
  have hG : HasCompactSupport g := hF.comp_homeomorph (Homeomorph.neg ℂ)
  let L := ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)
  let Q := L.precompL ℂ
  let R := Q.precompR ℂ
  have h₁ (y : ℂ) := hA.hasFDerivAt_convolution_left L ha
    (hg.continuous.locallyIntegrable (μ := volume)) y
  have h₂ := hG.hasFDerivAt_convolution_right Q
    ((ha.continuous_fderiv one_ne_zero).locallyIntegrable (μ := volume)) hg (0:ℂ)
  have h := second_derivative_symmetric_of_eventually_of_real
    (Eventually.of_forall h₁) h₂ w v
  let B := fun z : ℂ => R (fderiv ℝ A z) (fderiv ℝ g (0 - z))
  have hi : Integrable B volume :=
    (hG.fderiv ℝ).convolutionExists_right R
      ((ha.continuous_fderiv one_ne_zero).locallyIntegrable (μ := volume))
      (hg.continuous_fderiv one_ne_zero) (0:ℂ)
  have hh (a b : ℂ) : (∫ z, B z) a b =
      -(∫ z, fderiv ℝ A z b (fderiv ℝ f z a)) := by
    rw [integral_apply₂ hi a b,← integral_neg]
    apply integral_congr_ae
    filter_upwards with z
    change fderiv ℝ A z b (fderiv ℝ g (0-z) a) = _
    have he := ((hf.differentiable one_ne_zero) (-(0-z))).hasFDerivAt.comp (0-z)
      (hasFDerivAt_id (𝕜 := ℝ) (0-z)).neg
    change HasFDerivAt g _ _ at he
    rw [he.fderiv]
    change fderiv ℝ A z b (fderiv ℝ f (-(0-z)) (-a)) = _
    rw [zero_sub,neg_neg,map_neg,map_neg]
  change (∫ z, B z) w v = (∫ z, B z) v w at h
  rw [hh,hh] at h
  exact neg_injective h

end AncientKRF.Sphere.Calculus
end
