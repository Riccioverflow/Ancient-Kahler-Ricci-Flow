import KRFSphere.Vanishing
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Support

/-! # A scalar variation supported in a finite part of the half-line -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace AncientKRF.Sphere.Ray
set_option maxHeartbeats 600000

theorem positive_test {K : ℝ → ℝ} (hc : ∀ L : ℝ, ContinuousOn K (Icc 0 L))
    {t : ℝ} (ht : 0 ≤ t) (hp : 0 < K t) :
    ∃ D : ℝ, 0 < D ∧ ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧
      (∀ s, D ≤ s → ψ s = 0 ∧ deriv ψ s = 0) ∧
      0 < ∫ s in (0:ℝ)..D, ψ s * K s := by
  let D := t + 2
  have hD : 0 < D := by unfold D; positivity
  have htD : t ∈ Icc 0 D := ⟨ht,by unfold D; linarith⟩
  obtain ⟨δ,hδ,hk⟩ := Metric.continuousWithinAt_iff.mp (hc D t htD) (K t) hp
  have pos (s : ℝ) (hs : s ∈ Icc 0 D) (h : |s-t| < δ) : 0 < K s := by
    have h' := hk hs (by rwa [Real.dist_eq])
    rw [Real.dist_eq,abs_lt] at h'
    linarith
  let r := min δ 1
  have hr : 0 < r := lt_min hδ one_pos
  have h₁ : r ≤ 1 := min_le_right _ _
  have h₂ : r ≤ δ := min_le_left _ _
  let ψ := fun s : ℝ => s * expNegInvGlue (r^2-(s-t)^2)
  have hs : ContDiff ℝ ∞ ψ := contDiff_id.mul (expNegInvGlue.contDiff.comp
    (show ContDiff ℝ ∞ (fun s : ℝ => r^2-(s-t)^2) by fun_prop))
  have he (s : ℝ) (h : t+1 < s) : ψ s = 0 := by
    have ha : r ≤ s-t := by linarith
    simp [ψ,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hr.le ha 2))]
  refine ⟨D,hD,ψ,hs,by simp [ψ],?_,?_⟩
  · intro s h
    have h' : t+1 < s := by unfold D at h; linarith
    refine ⟨he s h',?_⟩
    have hh : ψ =ᶠ[𝓝 s] (fun _ => (0:ℝ)) := (lt_mem_nhds h').mono he
    rw [hh.deriv_eq,deriv_const]
  have hnn (s : ℝ) (h : s ∈ Ioc 0 D) : 0 ≤ ψ s * K s := by
    by_cases hx : |s-t| < r
    · exact mul_nonneg (mul_nonneg h.1.le (expNegInvGlue.nonneg _))
        (pos s (Ioc_subset_Icc_self h) (hx.trans_le h₂)).le
    have ha := pow_le_pow_left₀ hr.le (not_lt.mp hx) 2
    rw [sq_abs] at ha
    simp [ψ,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr ha)]
  let s := t + r/2
  have h₃ : 0 < s := by unfold s; linarith
  have hm : s ∈ Icc 0 D := ⟨h₃.le,by unfold s D; linarith⟩
  have h₄ : 0 < ψ s * K s := by
    refine mul_pos (mul_pos h₃ (expNegInvGlue.pos_of_pos ?_)) (pos s hm ?_)
    · unfold s
      nlinarith
    · unfold s
      rw [add_sub_cancel_left,abs_of_pos (half_pos hr)]
      linarith
  have hh := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hD (continuousOn_const (c := (0:ℝ))) (hs.continuous.continuousOn.mul (hc D))
    hnn ⟨s,hm,h₄⟩
  simpa using hh

end AncientKRF.Sphere.Ray
end
