import KRFSlope.Along

/-! # A one-dimensional estimate for a concave potential. -/
noncomputable section
open Set
namespace AncientKRF
namespace Slope

/-- Near the left endpoint, a Lipschitz function stays at least half
its initial lower bound. Only an upper bound on the rate of decrease is used. -/
theorem half {F : ℝ → ℝ} {C a r : ℝ} (h0 : a ≤ F 0)
    (hd : ∀ s, ∃ v, HasDerivAt F v s ∧ |v| ≤ C) (hr : C*r ≤ a/2)
    (hc : 0 ≤ C) {t : ℝ} (ht : t ∈ Ioo 0 r) :
    a/2 ≤ F t := by
  have d : Differentiable ℝ F := fun x => (hd x).choose_spec.1.differentiableAt
  obtain ⟨u,_,hu⟩ := exists_deriv_eq_slope F ht.1 d.continuous.continuousOn d.differentiableOn
  obtain ⟨v,hv,hc'⟩ := hd u
  rw [hv.deriv, sub_zero, eq_div_iff ht.1.ne'] at hu
  nlinarith [mul_le_mul_of_nonneg_right (abs_le.mp hc').1 ht.1.le,
    mul_le_mul_of_nonneg_left ht.2.le hc]

/-- If u'' = −F and the right endpoint is critical, then the slope
at the left cannot be small when F starts positive with bounded derivative. -/
theorem slope {C a : ℝ} (hc : 0 ≤ C) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (u F : ℝ → ℝ) (L : ℝ), 1 ≤ L →
      ContDiff ℝ 2 u → (∀ t, deriv (deriv u) t = - F t) →
      (∀ t, 0 ≤ F t) → (∀ t, ∃ v, HasDerivAt F v t ∧ |v| ≤ C) →
      a ≤ F 0 → deriv u L = 0 → δ ≤ deriv u 0 := by
  let r := a / (2*(C+a))
  have h : 0 < r := by unfold r; positivity
  have r1 : r ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*(C+a))).mpr (by linarith)
  have ra : C*r ≤ a/2 := by
    unfold r
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨a/2*r,by positivity,?_⟩
  intro u F L hl hu h2 hf hd h0 hz
  have d := (hu.deriv' (n := 1)).differentiable (by norm_num)
  have anti := antitone_of_deriv_nonpos d (fun t => (h2 t).trans_le (neg_nonpos.mpr (hf t)))
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope (deriv u) h d.continuous.continuousOn d.differentiableOn
  rw [h2, sub_zero, eq_div_iff h.ne'] at he
  have hq := half h0 hd ra hc ht
  nlinarith [mul_le_mul_of_nonneg_right hq h.le,anti (r1.trans hl)]

end Slope
end AncientKRF
