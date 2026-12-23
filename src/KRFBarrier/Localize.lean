import KRFBarrier.Unit

/-! # Uniform localization of a possible loss of positivity. -/
noncomputable section
namespace AncientKRF.Harnack

variable {C ε x δ ψ τ ρ : ℝ}

/-- A bound valid even when the unshifted mixed term is negative. -/
def level (C ε : ℝ) : ℝ := 1 + C + C^2 / (2*ε)

theorem level_pos (hc : 0 ≤ C) (he : 0 < ε) : 0 < level C ε := by
  unfold level
  positivity

theorem localize (hc : 0 ≤ C) (he : 0 < ε) (hp : ε ≤ ψ)
    (ht : 0 < τ) (hr : 1 ≤ ρ) (hd : ψ * (1 + τ⁻¹^2) * ρ ≤ δ)
    (hx : 0 ≤ x) (hz : δ + ψ*x ≤ C * (1 + Real.sqrt x)) :
    ε / level C ε ≤ τ ∧ ρ ≤ level C ε / ε ∧ x ≤ 2 * level C ε / ε := by
  have hψ := he.trans_le hp
  have hρ : 0 ≤ ρ := by linarith
  have h1 : C * Real.sqrt x ≤ C^2 / (2*ε) + ε*x/2 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (C - ε*Real.sqrt x),congrArg (fun r => ε^2 * r) (Real.sq_sqrt hx)]
  have h2 : δ + ε*x/2 ≤ level C ε := by
    unfold level
    linarith only [h1,hz,mul_le_mul_of_nonneg_right hp hx]
  have h3 : δ ≤ level C ε := by linarith only [h2, mul_nonneg he.le hx]
  have h4 : ψ * (1 + τ⁻¹^2) ≤ δ :=
    (le_mul_of_one_le_right (by positivity) hr).trans hd
  have h5 : ε ≤ ψ * (1 + τ⁻¹^2) :=
    hp.trans (le_mul_of_one_le_right hψ.le (le_add_of_nonneg_right (sq_nonneg _)))
  have hδ := h5.trans h4
  refine ⟨?_,?_,?_⟩
  · have h6 : τ⁻¹ ≤ 1 + τ⁻¹^2 := by nlinarith [sq_nonneg (τ⁻¹ - 1)]
    have h7 : ε * τ⁻¹ ≤ level C ε :=
      (mul_le_mul hp h6 (by positivity) hψ.le).trans (h4.trans h3)
    rw [← div_eq_mul_inv,div_le_iff₀ ht] at h7
    rw [div_le_iff₀ (level_pos hc he),mul_comm τ]
    exact h7
  · rw [le_div_iff₀ he,mul_comm]
    exact (mul_le_mul_of_nonneg_right h5 hρ).trans (hd.trans h3)
  · rw [le_div_iff₀ he]
    linarith only [h2,he,hδ]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {g : Form V} {J : V →ₗ[ℝ] V} {D : Data V} {w z : V}

theorem TestBounds.localize (a : TestBounds D J g τ⁻¹ C)
    (h : Euclidean g J) (he : 0 < ε) (hp : ε ≤ ψ)
    (ht : 0 < τ) (hr : 1 ≤ ρ) (hd : ψ * (1 + τ⁻¹^2) * ρ ≤ δ)
    (hw : g w w = 1) (hz : perturbed D J g δ ψ w z ≤ 0) :
    ε / level C ε ≤ τ ∧ ρ ≤ level C ε / ε ∧ g z z ≤ 2 * level C ε / ε := by
  rw [perturbed,penalty,hw,mul_one] at hz
  apply Harnack.localize a.nonneg he hp ht hr hd (h.nonneg z)
  linarith only [a.lower w z hw,hz]

end AncientKRF.Harnack
