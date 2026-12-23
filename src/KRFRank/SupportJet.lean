import KRFRank.PairSecond

/-! # The first two derivatives at a touching upper support -/
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace AncientKRF.Soliton

theorem support_jet {Z H L d : ℝ → ℝ} {a : ℝ}
    (hz : ContDiff ℝ ∞ Z) (hh : ContDiff ℝ ∞ H)
    (hz₀ : Z 0 = 0) (hl₀ : L 0 = 0) (hd₀ : d 0 = 0)
    (hl : ∀ᶠ t in 𝓝 0, HasDerivAt L (d t) t) (hd : HasDerivAt d a 0)
    (he : ∀ᶠ t in 𝓝 0, Z t ≤ H t * L t) :
    deriv Z 0 = 0 ∧ deriv (deriv Z) 0 ≤ H 0 * a := by
  let G (t : ℝ) := Z t - H t * L t
  let D (t : ℝ) := deriv Z t - (deriv H t * L t + H t * d t)
  have h₁ : ∀ᶠ t in 𝓝 0, HasDerivAt G (D t) t := by
    filter_upwards [hl] with t ht
    exact ((hz.differentiable (by simp) t).hasDerivAt).sub
      (((hh.differentiable (by simp) t).hasDerivAt).mul ht)
  have h₂ : HasDerivAt D (deriv (deriv Z) 0 - H 0 * a) 0 := by
    have h := (((contDiff_infty_iff_deriv.mp hz).2.differentiable (by simp) 0).hasDerivAt).sub
      (((((contDiff_infty_iff_deriv.mp hh).2.differentiable (by simp) 0).hasDerivAt).mul
        hl.self_of_nhds).add (((hh.differentiable (by simp) 0).hasDerivAt).mul hd))
    simp only [hl₀,hd₀,mul_zero,add_zero,zero_add] at h
    exact h
  have hm : IsLocalMax G 0 := by
    filter_upwards [he] with t ht
    change G t ≤ G 0
    simp only [G,hz₀,hl₀,mul_zero,sub_zero]
    exact sub_nonpos.mpr ht
  have h₃ := h₁.self_of_nhds.deriv.symm.trans hm.deriv_eq_zero
  simp only [D,hl₀,hd₀,mul_zero,add_zero,sub_zero] at h₃
  exact ⟨h₃,sub_nonpos.mp (TwoPlanes.AtSecond.nonpos ⟨D,h₁,h₂⟩ hm)⟩

end AncientKRF.Soliton
end
