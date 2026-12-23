import FullKRF.PicReaction

/-! # A four-phase test with a quadratic penalty on all four real vectors -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

open Filter Topology

theorem mass_scale (z : Vec ι) (s : ℂ) : mass (s • z) = ‖s‖^2 * mass z := by
  simp only [mass_sum,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]

namespace Form

variable {R : Form ι} {z w : Vec ι} {δ : ℝ}

/-- Vertical lower support of the sectional curvature by a quadratic with Hessian -2δ I. -/
def LowerTest (R : Form ι) (z w : Vec ι) (δ : ℝ) :=
  ∀ p q : Vec ι, 2 * R.sec z w - 2 * δ * (mass p + mass q) ≤
    R.sec (z+p) (w+q) + R.sec (z-p) (w-q)

theorem LowerTest.mixed_bound (h : R.LowerTest z w δ) (a b : Vec ι) :
    0 ≤ (R.mixed z w a b).re + δ * (mass a + mass b) := by
  let f := R.varying z w a b
  have aux (s : ℂ) : 2 * R.sec z w - 2 * δ * (‖s‖^2 * (mass a + mass b)) ≤ f s + f (-s) := by
    simpa only [f,varying,mass_scale,neg_smul,sub_eq_add_neg,mul_add] using h (s • a) (s • b)
  let F := fun t : ℝ => (R.mixed z w a b).re + δ * (mass a + mass b) + t^2 * R.sec a b
  have hF (t : ℝ) (ht : 0 < t) : 0 ≤ F t := by
    have h₁ := aux t
    have h₂ := aux (Complex.I*t)
    simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h₁ h₂
    have hf : f t + f (-t) + f (Complex.I*t) + f (-(Complex.I*t)) =
        4 * R.sec z w + 4 * t^2 * (R.mixed z w a b).re + 4 * t^4 * R.sec a b :=
      R.phase z w a b t
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*t^2 by positivity)
    unfold F
    linarith only [hf,h₁,h₂]
  have h₀ : 0 ≤ F 0 := ge_of_tendsto
    (show ContinuousWithinAt F (Set.Ioi 0) 0 from
      (show Continuous F by unfold F; fun_prop).continuousWithinAt)
    (eventually_mem_nhdsWithin.mono (fun _ ht => hF _ ht))
  simpa [F] using h₀

end Form

end AncientKRF.Paper.Isotropic
end
