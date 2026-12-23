import KRFRank.LevelTrim
import Mathlib.Tactic.Positivity

/-! # A uniform error bound on the m-th derivative on the shrinking interval -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace AncientKRF.Soliton
set_option maxHeartbeats 650000


theorem endTrim_bound (a b : ℝ) (k l m : ℕ) {σ : ℝ} (hσ : σ^2 = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ x, σ*(x-a) ∈ Icc (0:ℝ) ε →
      ε^m * |iteratedDeriv m (endTrim σ a b k l ε) x| ≤ ε^k * C := by
  let F (z : ℝ × ℝ) :=
    (σ*z.2)^k * (a+σ*z.1*z.2-b)^l * (1 - Real.smoothTransition (2*z.2-1))
  have hf : ContDiff ℝ ∞ F := by
    apply ContDiff.mul
    · fun_prop
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (show ContDiff ℝ ∞ (fun z : ℝ × ℝ => 2*z.2-1) by fun_prop))
  obtain ⟨C,hC,hh⟩ := partial_bounded hf m
  refine ⟨C,hC,fun ε hε x hx => ?_⟩
  let z := σ*(x-a)/ε
  have hz : z ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hx.1 hε.1.le,(div_le_one hε.1).mpr hx.2⟩
  have he : a+σ*ε*z = x := by
    have hp := hε.1.ne'
    unfold z
    field_simp
    linear_combination (x-a)*hσ
  have hF : (fun u => endTrim σ a b k l ε (a+σ*ε*u)) =
      fun u => ε^k * F (ε,u) := funext (trim_change hσ hε.1 a b k l)
  have hi := rescale_deriv _ (endTrim_smooth σ a b k l ε) a (σ*ε) z m
  rw [hF,iteratedDeriv_const_mul_field,he] at hi
  have ha : |σ| = 1 := by
    rcases sq_eq_one_iff.mp hσ with h|h <;> rw [h] <;> norm_num
  have hs := congrArg abs hi.symm
  rw [abs_mul,abs_pow,abs_mul,ha,one_mul,abs_of_pos hε.1,
    abs_mul,abs_of_nonneg (pow_nonneg hε.1.le _)] at hs
  rw [hs]
  exact mul_le_mul_of_nonneg_left (hh ε ⟨hε.1.le,hε.2⟩ z hz) (pow_nonneg hε.1.le _)

end AncientKRF.Soliton
end
