import KRFBarrier.Localize
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Exponential weights and the cancellation of the initial singularity. -/
noncomputable section
namespace AncientKRF.Harnack

def psi (ε L a t : ℝ) : ℝ := ε * Real.exp (L * (t-a))

def deltaFactor (ε L a t : ℝ) : ℝ := psi ε L a t * (1 + (t-a)⁻¹^2)

theorem psi_lower {ε L a t : ℝ} (he : 0 < ε) (hl : 0 ≤ L) (ht : a ≤ t) :
    ε ≤ psi ε L a t :=
  le_mul_of_one_le_right he.le (Real.one_le_exp_iff.mpr (mul_nonneg hl (sub_nonneg.mpr ht)))

theorem psi_deriv (ε L a t : ℝ) : HasDerivAt (psi ε L a) (L * psi ε L a t) t := by
  have h := (((hasDerivAt_id' t).sub_const a).const_mul L).exp.const_mul ε
  convert h using 1 <;> try rfl
  simp only [psi]; ring

theorem deltaFactor_deriv (ε L a t : ℝ) (ht : a < t) :
    HasDerivAt (deltaFactor ε L a)
      (L * deltaFactor ε L a t - 2 * (t-a)⁻¹^3 * psi ε L a t) t := by
  have n := ((hasDerivAt_id' t).sub_const a).inv (sub_pos.mpr ht).ne'
  have h := (psi_deriv ε L a t).mul ((n.pow 2).const_add 1)
  convert h using 1 <;> try rfl
  norm_num [deltaFactor,div_eq_mul_inv,Pi.pow_apply,Pi.inv_apply]
  simp only [← inv_pow]
  ring

theorem deltaFactor_heat {ε L a t ρ r K : ℝ}
    (he : 0 < ε) (ht : a < t) (hr : 1 ≤ ρ) (hk : -K*ρ ≤ r) :
    (L-K) * (deltaFactor ε L a t * ρ) ≤
      (L * deltaFactor ε L a t - 2 * (t-a)⁻¹^3 * psi ε L a t) * ρ +
        deltaFactor ε L a t * r + 2 * (t-a)⁻¹ * (deltaFactor ε L a t * ρ) := by
  have h1 : 0 < psi ε L a t := mul_pos he (Real.exp_pos _)
  have h2 : 0 ≤ ρ := by linarith
  have h3 : 0 < t-a := sub_pos.mpr ht
  have h4 := mul_le_mul_of_nonneg_left hk
    (show 0 ≤ psi ε L a t * (1 + (t-a)⁻¹^2) by positivity)
  unfold deltaFactor
  linarith only [h4, show 0 ≤ (t-a)⁻¹*psi ε L a t*ρ by positivity]

end AncientKRF.Harnack
