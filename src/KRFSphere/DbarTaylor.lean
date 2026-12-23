import KRFSphere.DbarApprox

/-! # Centering the Dolbeault equation by a real affine map -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

variable {x y s : ℂ} {R M : ℝ}

variable {H K : ℝ}

def Half {G : Type*} [NormedAddCommGroup G] (g : ℂ → G) (H : ℝ) : Prop :=
  ∀ x y, ‖g y - g x‖ ≤ H * Real.sqrt ‖y-x‖

def remainderAt (f : ℂ → F) (x z : ℂ) : F :=
  f z - (f x + fderiv ℝ f x (z-x))

theorem remainder_smooth (hf : ContDiff ℝ ∞ f) (x : ℂ) :
    ContDiff ℝ ∞ (remainderAt f x) := by
  unfold remainderAt
  exact hf.sub (contDiff_const.add ((fderiv ℝ f x).contDiff.comp
    (contDiff_id.sub contDiff_const)))

theorem remainder_fderiv (hf : ContDiff ℝ ∞ f) (x z : ℂ) :
    fderiv ℝ (remainderAt f x) z = fderiv ℝ f z - fderiv ℝ f x := by
  let D := fderiv ℝ f x
  have ha : HasFDerivAt (fun y : ℂ => y-x) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).sub_const x
  have hb : HasFDerivAt (fun y : ℂ => f x + D (y-x)) D z :=
    (D.hasFDerivAt.comp z ha).const_add (f x)
  exact ((hf.differentiable (by decide) z).hasFDerivAt.sub hb).fderiv

theorem remainder_dbar (hf : ContDiff ℝ ∞ f) (x z : ℂ) :
    dbar (remainderAt f x) z = dbar f z - dbar f x := by
  rw [dbar,remainder_fderiv hf,sub_apply,sub_apply,smul_sub,sub_add_sub_comm,smul_sub]
  rfl

theorem remainder_estimate (hf : ContDiff ℝ ∞ f) (hH : 0 ≤ H)
    (hh : Half (fderiv ℝ f) H) (x y : ℂ) :
    ‖remainderAt f x y‖ ≤ H * Real.sqrt ‖y-x‖ * ‖y-x‖ := by
  unfold remainderAt
  rw [← sub_sub]
  have hy : y ∈ closedBall x ‖y-x‖ := by simp [mem_closedBall,dist_eq_norm]
  apply (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf.differentiable (by decide) z) _ (mem_closedBall_self (norm_nonneg _)) hy
  intro z hz
  rw [mem_closedBall,dist_eq_norm] at hz
  exact (hh x z).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz) hH)

theorem remainder_ball (hf : ContDiff ℝ ∞ f) (hH : 0 ≤ H)
    (hh : Half (fderiv ℝ f) H) (hy : y ∈ ball x R) :
    ‖remainderAt f x y‖ ≤ H * Real.sqrt R * R := by
  rw [mem_ball,dist_eq_norm] at hy
  exact (remainder_estimate hf hH hh x y).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy.le) hH) hy.le
      (norm_nonneg _) (by positivity))

variable [CompleteSpace F]

theorem approx_remainder (hf : ContDiff ℝ ∞ f) (hK : 0 ≤ K)
    (hk : Half (dbar f) K) (x : ℂ) (hr : 0 < R) :
    ∃ g : ℂ → F, (∀ z ∈ ball x R, DifferentiableAt ℂ g z) ∧
      ∀ z ∈ ball x R, ‖remainderAt f x z - g z‖ ≤ 4 * R * (K * Real.sqrt R) := by
  apply analytic_approx hr (remainder_smooth hf x) (by positivity)
  intro z hz
  rw [mem_closedBall,dist_eq_norm] at hz
  rw [remainder_dbar hf]
  exact (hk x z).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz) hK)

end AncientKRF.Sphere.Dolbeault
end
