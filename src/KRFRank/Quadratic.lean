import KRFRank.AffineMetric

/-! # Integrating a constant second derivative on the closed past -/
noncomputable section
open Set
namespace AncientKRF.TwoPlanes

theorem primitive_past {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Iic 0)) (h : ∀ s < (0:ℝ), HasDerivAt f (deriv g s) s)
    (hg : Differentiable ℝ g) {t : ℝ} (ht : t ≤ 0) :
    f t = f 0 + (g t - g 0) := by
  have hc : ContinuousOn (fun u => f u - g u) (Icc t 0) :=
    (hf.mono Icc_subset_Iic_self).sub hg.continuous.continuousOn
  have hd (s : ℝ) (hs : s ∈ Ico t 0) :
      HasDerivWithinAt (fun u => f u - g u) 0 (Ici s) s :=
    ((h s hs.2).sub (hg s).hasDerivAt).hasDerivWithinAt.congr_deriv (sub_self _)
  have he := constant_of_has_deriv_right_zero hc hd 0 (right_mem_Icc.mpr ht)
  linarith

theorem quadratic_past {V S : ℝ → ℝ} {P : ℝ}
    (hv : ContinuousOn V (Iic 0)) (hs : ContinuousOn S (Iic 0))
    (h₁ : ∀ s < (0:ℝ), HasDerivAt V (-S s) s)
    (h₂ : ∀ s < (0:ℝ), HasDerivAt S (-P) s)
    {t : ℝ} (ht : t ≤ 0) :
    S t = S 0 - t * P ∧ V t = V 0 - t * S 0 + t^2 * P / 2 := by
  have hd (s : ℝ) : HasDerivAt (fun a => a * -P) (-P) s := by
    simpa using (hasDerivAt_id' s).mul_const (-P)
  have he (s : ℝ) (hs' : s ≤ 0) : S s = S 0 - s * P := by
    have hh := primitive_past (g := fun a => a * -P) hs
      (fun u hu => (h₂ u hu).congr_deriv (hd u).deriv.symm)
      (fun u => (hd u).differentiableAt) hs'
    linarith
  let q := fun s : ℝ => s^2 * P / 2 - s * S 0
  have hq (s : ℝ) : HasDerivAt q (s * P - S 0) s := by
    apply ((((hasDerivAt_id' s).pow 2).mul_const P).div_const 2 |>.sub
      ((hasDerivAt_id' s).mul_const (S 0))).congr_deriv
    ring
  refine ⟨he t ht,?_⟩
  have hh := primitive_past (g := q) hv (fun u hu => (h₁ u hu).congr_deriv (by
    rw [(hq u).deriv,he u hu.le]; ring)) (fun u => (hq u).differentiableAt) ht
  unfold q at hh
  linarith

end AncientKRF.TwoPlanes
end
