import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Uniform derivative estimates for a rescaled cutoff -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace AncientKRF.Soliton
set_option maxHeartbeats 650000


theorem partial_smooth {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (m : ℕ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => iteratedDeriv m (fun t => F (z.1,t)) z.2) := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using hF
  | succ m ih =>
    let f := fun z : ℝ × ℝ => iteratedDeriv m (fun t => F (z.1,t)) z.2
    have hf : ContDiff ℝ ∞ f := ih
    have hh : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (0,1)) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have he (z : ℝ × ℝ) : iteratedDeriv (m+1) (fun t => F (z.1,t)) z.2 =
        fderiv ℝ f z (0,1) := by
      rw [iteratedDeriv_succ]
      have hd : HasDerivAt (fun t : ℝ => (z.1,t)) (0,1) z.2 :=
        (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
      exact ((hf.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2 hd).deriv
    simp_rw [he]
    exact hh

theorem partial_bounded {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1,
      |iteratedDeriv m (fun t => F (ε,t)) z| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fun z : ℝ × ℝ => iteratedDeriv m (fun t => F (z.1,t)) z.2)
    ((partial_smooth hF m).continuous.continuousOn :
      ContinuousOn _ ((Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)))
  refine ⟨|C|,abs_nonneg _,fun ε hε t ht => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC (ε,t) ⟨hε,ht⟩).trans (le_abs_self C)

end AncientKRF.Soliton
end
