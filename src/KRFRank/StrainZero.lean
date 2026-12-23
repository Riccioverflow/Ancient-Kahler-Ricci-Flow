import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # Two sided uniqueness for a scalar energy inequality -/
namespace AncientKRF.Sphere.Dolbeault

theorem energy_zero {f r : ℝ → ℝ} {C : ℝ} (h : ∀ t, HasDerivAt f (r t) t)
    (hb : ∀ t, |r t| ≤ C * f t) (hn : ∀ t, 0 ≤ f t) (h₀ : f 0 = 0) (t : ℝ) : f t = 0 := by
  have hd (a s : ℝ) : HasDerivAt (fun s => Real.exp (a*s) * f s)
      (Real.exp (a*s) * (a*f s + r s)) s := by
    have hh := (((hasDerivAt_id' s).const_mul a).exp.mul (h s))
    convert hh using 1
    ring
  refine le_antisymm ?_ (hn t)
  rcases le_total t 0 with ht | ht
  · have hm : Monotone (fun s => Real.exp (C*s) * f s) := by
      refine monotone_of_deriv_nonneg (fun s => (hd C s).differentiableAt) fun s => ?_
      rw [(hd C s).deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (hb s)).1])
    have he := hm ht
    simp only [h₀,mul_zero] at he
    exact nonpos_of_mul_nonpos_right he (Real.exp_pos _)
  have hm : Antitone (fun s => Real.exp (-C*s) * f s) := by
    refine antitone_of_deriv_nonpos (fun s => (hd (-C) s).differentiableAt) fun s => ?_
    rw [(hd (-C) s).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [(abs_le.mp (hb s)).2])
  have he := hm ht
  simp only [h₀,mul_zero] at he
  exact nonpos_of_mul_nonpos_right he (Real.exp_pos _)

end AncientKRF.Sphere.Dolbeault
