import KRFSphere.WeakStokes

/-! # The sign obstruction for a weak exterior derivative -/
noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology
namespace AncientKRF.Sphere.Calculus
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℂ → E} {A : ℂ → E →L[ℝ] ℝ} {r : ℂ → ℝ} {p : ℂ}

/-- Evaluate d(A df) without differentiating f twice. -/
def curl (A : ℂ → E →L[ℝ] ℝ) (f : ℂ → E) (v w z : ℂ) : ℝ :=
  fderiv ℝ A z v (fderiv ℝ f z w) - fderiv ℝ A z w (fderiv ℝ f z v)

/-- The coefficient of dr ∧ A df. -/
def wedge (r : ℂ → ℝ) (A : ℂ → E →L[ℝ] ℝ) (f : ℂ → E) (v w z : ℂ) : ℝ :=
  fderiv ℝ r z v * A z (fderiv ℝ f z w) - fderiv ℝ r z w * A z (fderiv ℝ f z v)

theorem curl_sign (ha : ContDiff ℝ 1 A) (hA : HasCompactSupport A)
    (hf : ContDiff ℝ 1 f) (hF : HasCompactSupport f)
    {v w : ℂ} (h : ∀ z, 0 ≤ curl A f v w z) (hp : 0 < curl A f v w p) : False := by
  let B := fun (a b z : ℂ) => fderiv ℝ A z a (fderiv ℝ f z b)
  have hc (a b : ℂ) : Continuous (B a b) :=
    ((ha.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hi (a b : ℂ) : Integrable (B a b) volume := by
    apply (hc a b).integrable_of_hasCompactSupport
    apply (hA.fderiv ℝ).mono
    intro z hz
    change fderiv ℝ A z ≠ 0
    intro he
    apply hz
    simp [B,he]
  have hp' := integral_pos_of_integrable_nonneg_ne_zero ((hc v w).sub (hc w v))
    ((hi v w).sub (hi w v)) h hp.ne'
  change 0 < ∫ z, B v w z - B w v z at hp'
  have he : (∫ z, B v w z) = ∫ z, B w v z := mixed ha hA hf hF v w
  rw [integral_sub (hi v w) (hi w v),he,sub_self] at hp'
  exact (lt_irrefl _ hp')

theorem curl_mul (hr : DifferentiableAt ℝ r p) (ha : DifferentiableAt ℝ A p) (v w : ℂ) :
    curl (fun z => r z • A z) f v w p =
      r p * curl A f v w p + wedge r A f v w p := by
  have hd := (hr.hasFDerivAt.smul ha.hasFDerivAt).fderiv
  unfold curl wedge
  change fderiv ℝ (fun z => r z • A z) p = _ at hd
  rw [hd]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  ring

end AncientKRF.Sphere.Calculus
end
