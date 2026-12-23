import KRFRank.PhaseStrict

/-! # Uniform positivity of the first derivative immediately after a positive second variation -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF.Soliton
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [Fintype ι]

open TwoPlanes

theorem uniform_second_slope (B : ℝ → ι → ι → ℝ) (σ : ℝ)
    (hB : ∀ i j, ∃ a, AtSecond (fun t => B t i j) a)
    (hp : ∀ c : ι → ℝ, ‖c‖ = 1 →
      HasDerivAt (fun t => frameQuad c (B t)) 0 0 ∧
      ∃ a, AtSecond (fun t => frameQuad c (B t)) a ∧ 0 < σ*a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ c : ι → ℝ, c ≠ 0 →
      0 < σ * deriv (fun s => frameQuad c (B s)) t := by
  obtain ⟨D,hD,hd⟩ := matrix_second B hB
  have he (c : ι → ℝ) :
      ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun t => frameQuad c (B t)) (frameQuad c (D s)) s :=
    hD.mono fun s hs => (frameQuad c).hasFDerivAt.comp_hasDerivAt s hs
  have hd' (c : ι → ℝ) (hc : ‖c‖ = 1) :
      0 < deriv (fun t => frameQuad c (σ • D t)) 0 := by
    obtain ⟨_,a,⟨u,h₁,h₂⟩,ha⟩ := hp c hc
    have h₃ : (fun t => frameQuad c (D t)) =ᶠ[𝓝 (0:ℝ)] u :=
      ((he c).and h₁).mono fun _ h => h.1.unique h.2
    simp only [map_smul,smul_eq_mul]
    rw [((h₂.congr_of_eventuallyEq h₃).const_mul σ).deriv]
    exact ha
  have hh := uniform_quadratic_rise (fun t => σ • D t) (hd.const_smul σ) hd'
  filter_upwards [hh,hD.filter_mono nhdsWithin_le_nhds] with t ht h
  intro c hc
  have h' : HasDerivAt (fun s => frameQuad c (B s)) (frameQuad c (D t)) t :=
    (frameQuad c).hasFDerivAt.comp_hasDerivAt t h
  rw [h'.deriv]
  let u := ‖c‖⁻¹ • c
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hc
  have hz : frameQuad u (D 0) = 0 := (he u).self_of_nhds.unique (hp u hu).1
  have h₁ := ht u hu
  simp only [map_smul,smul_eq_mul,hz,mul_zero] at h₁
  unfold u at h₁
  rw [frameQuad_smul,mul_left_comm σ] at h₁
  exact pos_of_mul_pos_right h₁ (sq_nonneg _)

end AncientKRF.Soliton
end
