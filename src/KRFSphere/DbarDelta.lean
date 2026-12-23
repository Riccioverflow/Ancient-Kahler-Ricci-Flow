import KRFSphere.DbarTaylor
import KRFSphere.CauchyDifference

/-! # Bounding the difference of two real derivatives -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

variable {x y s : ℂ} {R M : ℝ}

variable {H K B : ℝ}

def delta (f : ℂ → F) (x y s : ℂ) : F :=
  (f (y+s) - f y) - (f (x+s) - f x)

omit [NormedSpace ℂ F] in
theorem delta_error {g : ℂ → F} (h₁ : ‖f (y+s) - g (y+s)‖ ≤ B)
    (h₂ : ‖f y - g y‖ ≤ B) (h₃ : ‖f (x+s) - g (x+s)‖ ≤ B) (h₄ : ‖f x - g x‖ ≤ B) :
    ‖delta f x y s‖ ≤ ‖delta g x y s‖ + 4 * B := by
  have e : delta f x y s = delta g x y s +
      (((f (y+s) - g (y+s)) - (f y - g y)) - ((f (x+s) - g (x+s)) - (f x - g x))) := by
    unfold delta
    abel
  rw [e]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans
  linarith

theorem delta_derivative (hf : ContDiff ℝ ∞ f) (hH : 0 ≤ H)
    (hh : Half (fderiv ℝ f) H) (x y s : ℂ) :
    ‖(fderiv ℝ f y - fderiv ℝ f x) s‖ ≤
      ‖delta (remainderAt f x) x y s‖ + 2 * (H * Real.sqrt ‖s‖ * ‖s‖) := by
  have h (z : ℂ) : ‖remainderAt f z (z+s)‖ ≤ H * Real.sqrt ‖s‖ * ‖s‖ := by
    simpa only [add_sub_cancel_left] using remainder_estimate hf hH hh z (z+s)
  have e : (fderiv ℝ f y - fderiv ℝ f x) s = delta (remainderAt f x) x y s +
      (remainderAt f x (x+s) - remainderAt f y (y+s)) := by
    simp only [delta,remainderAt,sub_apply,map_sub,map_add]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    ((norm_sub_le _ _).trans (by linarith [h x,h y])))

variable [CompleteSpace F]

theorem delta_bound (hf : ContDiff ℝ ∞ f) (hH : 0 ≤ H) (hh : Half (fderiv ℝ f) H)
    (hK : 0 ≤ K) (hk : Half (dbar f) K) (hr : 0 < R)
    (hy : ‖y-x‖ ≤ R/8) (hs : ‖s‖ ≤ R/4) :
    ‖(fderiv ℝ f y - fderiv ℝ f x) s‖ ≤
      (((H + 4*K)*Real.sqrt R*R / (R/4) * ‖s‖) / (R/4/4) * ‖y-x‖ +
      4*(4*R*(K*Real.sqrt R))) + 2*(H*Real.sqrt ‖s‖*‖s‖) := by
  obtain ⟨g,hg,he⟩ := approx_remainder hf hK hk x hr
  have h (z : ℂ) (hz : z ∈ ball x R) : ‖g z‖ ≤ (H + 4*K)*Real.sqrt R*R := by
    have h₁ := he z hz
    have h₂ := remainder_ball hf hH hh hz
    rw [norm_sub_rev] at h₁
    linarith only [h₁,h₂,norm_sub_norm_le (g z) (remainderAt f x z)]
  have h₁ : y+s ∈ ball x R := by
    rw [mem_ball,dist_eq_norm,add_sub_right_comm]
    linarith [norm_add_le (y-x) s]
  have h₂ : y ∈ ball x R := by rw [mem_ball,dist_eq_norm]; linarith
  have h₃ : x+s ∈ ball x R := by rw [mem_ball,dist_eq_norm,add_sub_cancel_left]; linarith
  apply (delta_derivative hf hH hh x y s).trans
  apply add_le_add _ le_rfl
  apply (delta_error (he _ h₁) (he _ h₂) (he _ h₃) (he _ (mem_ball_self hr))).trans
  exact add_le_add (analytic_rectangle hr hg h hy hs) le_rfl

end AncientKRF.Sphere.Dolbeault
end
