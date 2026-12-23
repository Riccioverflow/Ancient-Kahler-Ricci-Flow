import KRFSphere.DbarCharts

/-! # A disk estimate for the normal inverse -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

variable {x y s : ℂ} {R M : ℝ}

variable {K : ℝ} {g : ℂ → F}

theorem DiskBound.extend (hf : DiskBound f K) (hg : DiskBound g K)
    (h : Matches normalForm f g) (hk : 0 ≤ K) : Half f (16*K) := by
  have he : Matches normalForm g f := h.flip (fun _ hz => normal_weight.form_inverse hz)
  have hsup (w : ℂ) : ‖f w‖ ≤ 4*K := by
    rcases le_total ‖w‖ 4 with hw|hw
    · linarith [hf.1 w hw]
    obtain ⟨hw',_,hi,hw''⟩ := recip_basic (x := w) (by linarith)
    rw [he w hw',norm_smul]
    exact mul_le_mul hw'' (hg.1 _ hi) (norm_nonneg _) (by norm_num)
  intro x y
  rcases le_total 1 ‖y-x‖ with hd|hd
  · have ht : ‖f y - f x‖ ≤ 16*K := by linarith [hsup y,hsup x,norm_sub_le (f y) (f x)]
    exact ht.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hd))
  rcases le_total ‖x‖ 2 with hx|hx
  · have hy : ‖y‖ ≤ 4 := by linarith [norm_sub_norm_le y x]
    exact (hf.2 x y (by linarith) hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hx' : 1 ≤ ‖x‖ := by linarith
  have hy : 1 ≤ ‖y‖ := by
    have h' := norm_sub_norm_le x y
    rw [norm_sub_rev] at h'
    linarith
  obtain ⟨nx,_,ix,_⟩ := recip_basic hx'
  obtain ⟨ny,_,iy,my⟩ := recip_basic hy
  obtain ⟨hi,hm⟩ := recip_lip hx' hy
  have hs : Real.sqrt ‖invChart y - invChart x‖ ≤ 2*Real.sqrt ‖y-x‖ := by
    have t := Real.sqrt_le_sqrt hi
    rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at t
    exact t
  have h₁ := (hg.2 _ _ ix iy).trans (mul_le_mul_of_nonneg_left hs hk)
  have h₂ : ‖normalForm y - normalForm x‖ ≤ 8 * Real.sqrt ‖y-x‖ := by
    exact hm.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
      (by nlinarith [norm_nonneg (y-x)])) (by norm_num))
  have e : f y - f x = normalForm y • (g (invChart y) - g (invChart x)) +
      (normalForm y - normalForm x) • g (invChart x) := by
    rw [he _ ny,he _ nx,smul_sub,sub_smul]
    abel
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  apply (add_le_add (mul_le_mul my h₁ (norm_nonneg _) (by norm_num))
    (mul_le_mul h₂ (hg.1 _ ix) (norm_nonneg _) (by positivity))).trans
  exact le_of_eq (by ring)

end AncientKRF.Sphere.Dolbeault
end
