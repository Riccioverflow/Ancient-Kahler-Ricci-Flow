import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dirichlet lower bound for a scalar Jacobi equation via a conserved Wronskian -/
noncomputable section
namespace AncientKRF.Paper.Smith
open Set Function
variable {X : Type*}
set_option maxHeartbeats 750000


open Real

theorem frequency {c : ℝ} (hc : 0 ≤ c) (f d : ℝ → ℝ)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0) (hd : d 0 = 1)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (d t) t)
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt d (-(c*f t)) t) :
    π^2 ≤ c := by
  have test (z y : ℝ → ℝ) (hz : z 1 = 0)
      (h₁' : ∀ t, HasDerivAt z (y t) t) (h₂' : ∀ t, HasDerivAt y (-(c*z t)) t) :
      z 0 = 0 := by
    let W := fun t => d t * z t - f t * y t
    have hW (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt W 0 t := by
      convert ((h t ht).mul (h₁' t)).sub ((hf t ht).mul (h₂' t)) using 1
      ring
    have he := constant_of_has_deriv_right_zero (f := W) (a := 0) (b := 1)
      (fun t ht => (hW t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hW t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) 1 (right_mem_Icc.mpr zero_le_one)
    simpa [W,hd,h₀,h₁,hz] using he.symm
  rcases hc.eq_or_lt with hcz|hcp
  · subst c
    have he := test (fun t => t-1) (fun _ => 1) (sub_self _)
      (fun t => (hasDerivAt_id' t).sub_const 1)
      (fun t => by simpa using hasDerivAt_const t (1:ℝ))
    norm_num at he
  let a := √c
  have ha : 0 < a := sqrt_pos.mpr hcp
  have hsq : a^2 = c := sq_sqrt hc
  have hlin (t : ℝ) : HasDerivAt (fun t => (t-1)*a) a t := by
    simpa using ((hasDerivAt_id' t).sub_const 1).mul_const a
  have hz := test (fun t => sin ((t-1)*a)) (fun t => cos ((t-1)*a)*a)
    (by simp) (fun t => (hlin t).sin) (fun t => by
      convert (hlin t).cos.mul_const a using 1
      rw [← hsq]
      ring)
  simp only [zero_sub,neg_one_mul,sin_neg,neg_eq_zero] at hz
  have hb : π ≤ a := le_of_not_gt fun ha' => (sin_pos_of_pos_of_lt_pi ha ha').ne' hz
  nlinarith only [hsq,hb,pi_pos]


end AncientKRF.Paper.Smith
end
