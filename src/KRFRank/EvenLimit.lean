import KRFRank.EvenKernel

/-! # The even-dimensional kernel concentrates at the center -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace AncientKRF.Soliton.Localization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

set_option maxHeartbeats 650000

theorem radial_limit {m : ℕ} (hd : Module.finrank ℝ E = 2*m)
    {K s : Set E} (hK : IsCompact K) (hsub : s ⊆ K) (hs : MeasurableSet s) (h₀ : s ∈ 𝓝 (0:E))
    {F : ℝ → E → ℝ} (hf : ContinuousOn (fun p : ℝ × E => F p.1 p.2) (Icc 0 1 ×ˢ K)) :
    Tendsto (fun ε => ∫ z in s, radial m ε z * F ε z ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (radialMass μ m * F 0 0)) := by
  classical
  let H (ε : ℝ) (x : E) := radial m 1 x * s.indicator (F ε) (Real.sqrt ε • x)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hf
  have hi : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Icc (0 : ℝ) 1 :=
    mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self
  have hm : ∀ᶠ ε : ℝ in 𝓝[>] 0, AEStronglyMeasurable (H ε) μ := by
    filter_upwards [hi] with ε hε
    have ht : ContinuousOn (F ε) s :=
      hf.comp (f := fun z : E => (ε,z)) (continuousOn_const.prodMk continuousOn_id)
        (fun _ h => ⟨hε,hsub h⟩)
    have hg : Measurable (s.indicator (F ε)) :=
      ht.measurable_piecewise continuous_zero.continuousOn hs
    exact (radial_int μ hd).aestronglyMeasurable.mul
      (hg.comp (measurable_const.smul measurable_id)).aestronglyMeasurable
  have hb : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ x ∂μ, ‖H ε x‖ ≤ ‖radial m 1 x‖ * |C| := by
    filter_upwards [hi] with ε hε
    filter_upwards with x
    unfold H
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    by_cases hx : Real.sqrt ε • x ∈ s
    · rw [indicator_of_mem hx]
      exact (hC (ε,_) ⟨hε,hsub hx⟩).trans (le_abs_self C)
    rw [indicator_of_notMem hx,norm_zero]
    exact abs_nonneg C
  have hl (x : E) : Tendsto (fun ε => H ε x) (𝓝[>] (0:ℝ)) (𝓝 (radial m 1 x * F 0 0)) := by
    have hz : Tendsto (fun ε : ℝ => Real.sqrt ε • x) (𝓝[>] 0) (𝓝 (0:E)) := by
      have hc : Continuous (fun r : ℝ => Real.sqrt r • x) := Real.continuous_sqrt.smul continuous_const
      simpa using (hc.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    have ht : Tendsto (fun ε : ℝ => (ε,Real.sqrt ε • x)) (𝓝[>] 0) (𝓝[Icc 0 1 ×ˢ K] (0,0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).prodMk_nhds hz,hi.and (hz.eventually
          (show ∀ᶠ z in 𝓝 (0:E), z ∈ K from mem_of_superset h₀ hsub))⟩
    have hp := hf (0,0) ⟨left_mem_Icc.mpr zero_le_one,hsub (mem_of_mem_nhds h₀)⟩
    refine (tendsto_const_nhds.mul (hp.tendsto.comp ht)).congr' ?_
    filter_upwards [hz h₀] with ε hε
    change Real.sqrt ε • x ∈ s at hε
    simp only [Function.comp_apply,H,indicator_of_mem hε]
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (F := H) (f := fun z => radial m 1 z * F 0 0) (fun z => ‖radial m 1 z‖ * |C|) hm hb
      ((radial_int μ hd).norm.mul_const _) (Eventually.of_forall hl)
  rw [integral_mul_const] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hh := radial_change μ hd (show 0 < ε from hε) (s.indicator (F ε))
  refine hh.symm.trans ?_
  rw [← integral_indicator hs]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    by_cases h : x ∈ s <;> simp [h])

end AncientKRF.Soliton.Localization
end
