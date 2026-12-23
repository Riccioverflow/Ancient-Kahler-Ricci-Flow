import KRFSphere.DbarUniform

/-! # Interior estimates for first and mixed finite differences -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

variable {x y s : ℂ} {R M : ℝ}

theorem analytic_lip (hr : 0 < R) (hf : ∀ z ∈ ball x R, DifferentiableAt ℂ f z)
    (hm : ∀ z ∈ ball x R, ‖f z‖ ≤ M) {a b : ℂ}
    (ha : a ∈ closedBall x (R/2)) (hb : b ∈ closedBall x (R/2)) :
    ‖f b - f a‖ ≤ M / (R/4) * ‖b-a‖ := by
  have hi : closedBall x (R/2) ⊆ ball x R :=
    closedBall_subset_ball (by linarith)
  apply (convex_closedBall x (R/2)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hf z (hi hz)) _ ha hb
  intro z hz
  have h : closedBall z (R/4) ⊆ ball x R := by
    intro w hw
    exact mem_ball.mpr (by linarith [mem_closedBall.mp hz,mem_closedBall.mp hw,dist_triangle w z x])
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
  · apply DifferentiableOn.diffContOnCl
    intro w hw
    exact (hf w (h (closure_ball_subset_closedBall hw))).differentiableWithinAt
  exact fun w hw => hm w (h (sphere_subset_closedBall hw))

theorem analytic_rectangle (hr : 0 < R) (hf : ∀ z ∈ ball x R, DifferentiableAt ℂ f z)
    (hm : ∀ z ∈ ball x R, ‖f z‖ ≤ M) (hy : ‖y-x‖ ≤ R/8) (hs : ‖s‖ ≤ R/4) :
    ‖(f (y+s) - f y) - (f (x+s) - f x)‖ ≤
      (M / (R/4) * ‖s‖) / (R/4/4) * ‖y-x‖ := by
  let g (w : ℂ) := f (w+s) - f w
  have h (z : ℂ) (hz : z ∈ ball x (R/4)) :
      z ∈ closedBall x (R/2) ∧ z+s ∈ closedBall x (R/2) := by
    have hu := mem_ball.mp hz
    have he : dist (z+s) z = ‖s‖ := by rw [dist_eq_norm,add_sub_cancel_left]
    constructor <;> apply mem_closedBall.mpr <;> linarith [dist_triangle (z+s) z x]
  have hi : closedBall x (R/2) ⊆ ball x R := closedBall_subset_ball (by linarith)
  refine analytic_lip (f := g) (R := R/4) (x := x) (by positivity) ?_ ?_
    (mem_closedBall_self (by positivity)) ?_
  · intro z hz
    exact ((hf _ (hi (h z hz).2)).comp z (differentiableAt_id.add_const s)).sub
      (hf z (hi (h z hz).1))
  · intro z hz
    simpa only [g,add_sub_cancel_left] using analytic_lip hr hf hm (h z hz).1 (h z hz).2
  · rw [mem_closedBall,dist_eq_norm]
    linarith

end AncientKRF.Sphere.Dolbeault
end
