import FullKRF.LocalSupport

/-! # Comparison at a last contact with a smooth upper support -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace AncientKRF
namespace Paper

/-- Only contact points in the open time interval require a derivative.
The arguments allow a square-root singularity at the far endpoint. -/
theorem right_contact {l u : ℝ} {d f : ℝ → ℝ} (h : l ≤ u)
    (hd : ContinuousOn d (Icc l u)) (hf : ContinuousOn f (Icc l u)) (hi : d l < f l)
    (hs : ∀ z ∈ Ioo l u, d z = f z →
      ∃ (φ : ℝ → ℝ) (v w : ℝ), φ z = d z ∧ d ≤ᶠ[𝓝[>] z] φ ∧
        HasDerivAt φ v z ∧ HasDerivAt f w z ∧ v < w) :
    d u ≤ f u := by
  by_contra! he
  obtain ⟨z,⟨hz,hz'⟩,hm⟩ := (isCompact_Icc.inter_right
    (isClosed_Icc.isClosed_le hd hf)).exists_isMaxOn
      (show (Icc l u ∩ {x ∈ Icc l u | d x ≤ f x}).Nonempty from
        ⟨l,⟨le_rfl,h⟩,⟨le_rfl,h⟩,hi.le⟩) (continuous_id.continuousOn)
  have hu : z < u := hz.2.lt_of_ne fun eq => he.not_ge (eq ▸ hz'.2)
  have hout : ∀ᶠ y in 𝓝[>] z, f y < d y := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)] with y hy hy'
    have hzy : z < y := hy
    have hyu : y < u := hy'
    have hyI : y ∈ Icc l u := ⟨hz.1.trans hzy.le,hyu.le⟩
    exact lt_of_not_ge fun hle => hzy.not_ge (hm ⟨hyI,hyI,hle⟩)
  have hright : 𝓝[>] z ≤ 𝓝[Icc l u] z := by
    apply nhdsWithin_le_of_mem
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)] with y hy hy'
    exact ⟨hz.1.trans (le_of_lt hy),le_of_lt hy'⟩
  have heq := hz'.2.antisymm (le_of_tendsto_of_tendsto
    ((hf z hz).mono_left hright) ((hd z hz).mono_left hright) (hout.mono fun _ h' => h'.le))
  have hl : l < z := hz.1.lt_of_ne (fun eq => hi.ne (eq.symm ▸ heq))
  obtain ⟨φ,v,w,hφ,hup,hv,hw,hvw⟩ := hs z ⟨hl,hu⟩ heq
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (show z ∉ Ioi z by simp)).mp
    (hv.sub hw).hasDerivWithinAt
  obtain ⟨y,hy,hout',hup',hlt⟩ := ((show ∀ᶠ y in 𝓝[>] z, z < y from self_mem_nhdsWithin).and (hout.and
    (hup.and (ht.eventually (gt_mem_nhds (sub_neg.mpr hvw)))))).exists
  have hzy : z < y := hy
  have hfy : f y < φ y := hout'.trans_le hup'
  change slope (φ - f) z y < 0 at hlt
  rw [slope_def_field,Pi.sub_apply,Pi.sub_apply,hφ,heq,sub_self,sub_zero] at hlt
  exact hlt.not_ge (div_nonneg (sub_nonneg.mpr hfy.le) (sub_nonneg.mpr hzy.le))

end Paper
end AncientKRF
end
