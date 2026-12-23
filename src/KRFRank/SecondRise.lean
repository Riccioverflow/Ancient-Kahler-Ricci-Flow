import KRFRank.FrameQuadratic
import KRFRank.RightIncrease

/-! # Uniform second-order improvement on a finite coefficient sphere -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF.Soliton
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]

open TwoPlanes

theorem matrix_second (B : ℝ → ι → ι → ℝ)
    (hB : ∀ i j, ∃ a, AtSecond (fun t => B t i j) a) :
    ∃ D : ℝ → ι → ι → ℝ, (∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt B (D t) t) ∧
      DifferentiableAt ℝ D 0 := by
  choose a ha using hB
  unfold AtSecond at ha
  choose u hu hd using ha
  refine ⟨fun t i j => u i j t,?_,?_⟩
  · have ht : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i j, HasDerivAt (fun t => B t i j) (u i j t) t :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => hu i j
    exact ht.mono fun _ h => hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => h i j
  exact differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j =>
    (hd i j).differentiableAt

theorem uniform_second_rise (B : ℝ → ι → ι → ℝ) (σ : ℝ)
    (hB : ∀ i j, ∃ a, AtSecond (fun t => B t i j) a)
    (hp : ∀ c : ι → ℝ, ‖c‖ = 1 →
      HasDerivAt (fun t => frameQuad c (B t)) 0 0 ∧
      ∃ a, AtSecond (fun t => frameQuad c (B t)) a ∧ 0 < σ*a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ c : ι → ℝ, ‖c‖ = 1 →
      σ * frameQuad c (B 0) < σ * frameQuad c (B t) := by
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
  obtain ⟨ε,hε,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((uniform_quadratic_rise (fun t => σ • D t) (hd.const_smul σ) hd').and
      (hD.filter_mono nhdsWithin_le_nhds))
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  intro c hc
  have hz : frameQuad c (D 0) = 0 := (he c).self_of_nhds.unique (hp c hc).1
  have hn (s) (hs : s ∈ Icc 0 t) : HasDerivAt (fun t => σ * frameQuad c (B t))
      (σ * frameQuad c (D s)) s := by
    rcases hs.1.eq_or_lt with e|e
    · rw [← e]
      exact (he c).self_of_nhds.const_mul σ
    have h := (hh (show s ∈ Ioo 0 ε from ⟨e,hs.2.trans_lt ht.2⟩)).2
    exact ((frameQuad c).hasFDerivAt.comp_hasDerivAt s h).const_mul σ
  have hm : StrictMonoOn (fun t => σ * frameQuad c (B t)) (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hn s hs).continuousAt.continuousWithinAt)
    intro s hs
    rw [(hn s (interior_subset hs)).deriv]
    rw [interior_Icc] at hs
    have h := (hh (show s ∈ Ioo 0 ε from ⟨hs.1,hs.2.trans ht.2⟩)).1 c hc
    simpa only [map_smul,smul_eq_mul,hz,mul_zero] using h
  exact hm (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1

end AncientKRF.Soliton
end
