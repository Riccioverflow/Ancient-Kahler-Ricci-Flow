import KRFSphere.DbarDelta

/-! # Improving an arbitrary finite Hölder bound for the derivative -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : ℂ → F}

variable {H K : ℝ}

/-- Use a forward step of length d/64 and approximate on the disk of
radius 65536 d. The coefficient of H drops to one half. -/
theorem rescale_bound {d : ℝ} (hd : 0 < d) (H K : ℝ) :
    let R := 65536*d
    let S := d/64
    (((H + 4*K)*Real.sqrt R*R / (R/4) * S) / (R/4/4) * d +
      4*(4*R*(K*Real.sqrt R))) + 2*(H*Real.sqrt S*S) =
      S * ((H/2 + 17179869185*K) * Real.sqrt d) := by
  dsimp only
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 65536),Real.sqrt_div hd.le]
  have h₁ : Real.sqrt 65536 = 256 := by
    rw [show (65536:ℝ) = 256^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have h₂ : Real.sqrt 64 = 8 := by
    rw [show (64:ℝ) = 8^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [h₁,h₂]
  field_simp
  ring

theorem half_improve (hf : ContDiff ℝ ∞ f) (hH : 0 ≤ H) (hh : Half (fderiv ℝ f) H)
    (hK : 0 ≤ K) (hk : Half (dbar f) K) :
    Half (fderiv ℝ f) (H/2 + 17179869185*K) := by
  intro x y
  by_cases hy : y = x
  · simp [hy]
  let d := ‖y-x‖
  have hd : 0 < d := norm_sub_pos_iff.mpr hy
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro s hs
  have he : ‖(d/64) • s‖ = d/64 := by
    rw [norm_smul,hs,mul_one,Real.norm_of_nonneg (by positivity)]
  have h := delta_bound hf hH hh hK hk (x := x) (y := y) (s := (d/64) • s)
    (show 0 < 65536*d by positivity)
    (show d ≤ 65536*d/8 by linarith) (by rw [he]; linarith)
  rw [he,map_smul,norm_smul,Real.norm_of_nonneg (by positivity),
    rescale_bound hd H K] at h
  exact le_of_mul_le_mul_left h (by positivity)

end AncientKRF.Sphere.Dolbeault
end
