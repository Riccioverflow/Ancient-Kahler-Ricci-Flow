import KRFRank.SphericalRadius

/-! # Smooth stereographic tangent vector and its differential at the origin -/
noncomputable section
open scoped ContDiff
namespace AncientKRF.TwoPlanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def planeLinear (L : E →ₗ[ℝ] E) (u : E) : ℂ →L[ℝ] E :=
  Complex.reCLM.smulRight u + Complex.imCLM.smulRight (L u)

def poleVector (k : ℝ) (L : E →ₗ[ℝ] E) (u : E) (z : ℂ) : E :=
  (radialAtan z / k) • planeLinear L u z

variable (k : ℝ) (L : E →ₗ[ℝ] E) (u : E)

theorem poleVector_smooth : ContDiff ℝ ∞ (poleVector k L u) :=
  (radialAtan_smooth.div_const k).smul (planeLinear L u).contDiff

@[simp] theorem poleVector_zero : poleVector k L u 0 = 0 := by
  simp [poleVector]

theorem poleVector_derivative (v : ℂ) :
    fderiv ℝ (poleVector k L u) 0 v = (1/k) • (v.re • u + v.im • L u) := by
  have hd := ((radialAtan_smooth.div_const k).differentiable (by decide) 0).hasFDerivAt.smul
    (planeLinear L u).hasFDerivAt
  refine (congrArg (fun A : ℂ →L[ℝ] E => A v) hd.fderiv).trans ?_
  simp [planeLinear,radialAtan]

theorem poleVector_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    poleVector k L u (r • unitPhase θ) =
      sphereRadius k r • (Real.cos θ • u + Real.sin θ • L u) := by
  have hz : unitPhase θ ≠ 0 := norm_ne_zero_iff.mp (by rw [unitPhase_norm]; norm_num)
  have he : planeLinear L u (unitPhase θ) = Real.cos θ • u + Real.sin θ • L u := by
    simp [planeLinear]
  rw [poleVector,radialAtan,ite_eq_right (smul_ne_zero hr.ne' hz),norm_smul,Real.norm_eq_abs,
    abs_of_pos hr,unitPhase_norm,mul_one,map_smul,he,smul_smul]
  congr 1
  unfold sphereRadius
  by_cases hk : k = 0
  · simp [hk]
  field_simp

end AncientKRF.TwoPlanes
end
