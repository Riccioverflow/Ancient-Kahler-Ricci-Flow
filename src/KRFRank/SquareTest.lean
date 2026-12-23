import KRFRank.SquareDeriv

/-! # One-sided tests of either orientation with nonnegative third derivative -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace AncientKRF.Soliton.Newton
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {ε : ℝ}

def squareTest (ε σ c z u : ℝ) :=
  (σ/2) * squareRest ε (σ*(c-z)) (σ*(u-z))

theorem squareTest_smooth (he : 0 < ε) (σ c z : ℝ) :
    ContDiff ℝ ∞ (squareTest ε σ c z) := by
  apply contDiff_const.mul
  exact (squareRest_smooth he _).comp (by fun_prop : ContDiff ℝ ∞ fun u => σ*(u-z))

theorem squareTest_root (he : 0 < ε) (σ c z : ℝ) : SmoothRoot (squareTest ε σ c z) c 2 := by
  obtain ⟨Q,hQ,hq⟩ := squareRest_root he (σ*(c-z))
  refine ⟨fun u => σ^3/2 * Q (σ*(u-z)),by fun_prop,fun u => ?_⟩
  rw [squareTest,hq]
  ring

theorem squareTest_sign (he : 0 < ε) (σ c z u : ℝ) :
    0 ≤ iteratedDeriv 3 (squareTest ε σ c z) u := by
  let F := fun t => σ*(t-z)
  have hf (t) : HasDerivAt F σ t := by
    simpa [F] using (((hasDerivAt_id' t).sub_const z).const_mul σ)
  have h₁ : deriv (squareTest ε σ c z) =
      fun t => σ/2 * (squareD ε (F c) (F t) * σ) :=
    funext fun t => (((squareRest_deriv he (F c) (F t)).comp t (hf t)).const_mul (σ/2)).deriv
  have h₂ : deriv (fun t => σ/2 * (squareD ε (F c) (F t) * σ)) =
      fun t => σ/2 * (squareDD ε (F t) * σ * σ) :=
    funext fun t => ((((squareD_deriv he (F c) (F t)).comp t (hf t)).mul_const σ).const_mul (σ/2)).deriv
  have h₃ : deriv (fun t => σ/2 * (squareDD ε (F t) * σ * σ)) u =
      σ/2 * (3*ε^2 / radius ε (F u)^5 * σ * σ * σ) :=
    (((((squareDD_deriv he (F u)).comp u (hf u)).mul_const σ).mul_const σ).const_mul (σ/2)).deriv
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,h₁,h₂,h₃]
  have hp := radius_pos he (F u)
  convert (show 0 ≤ σ^4 * (3*ε^2 / radius ε (F u)^5) / 2 by positivity) using 1
  ring

end AncientKRF.Soliton.Newton
end
