import KRFRank.PairSecond
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # One-sided increase from first and second derivative data -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF.Soliton
open TwoPlanes
variable {F : ℝ → ℝ} {a σ : ℝ}

theorem right_rise (h : HasDerivAt F a 0) (ha : 0 < σ*a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), σ * F 0 < σ * F t := by
  have hs := (h.const_mul σ).tendsto_slope_zero_right.eventually (lt_mem_nhds ha)
  filter_upwards [hs,self_mem_nhdsWithin] with t ht ht'
  change 0 < t⁻¹ • (σ * F (0+t) - σ * F 0) at ht
  rw [zero_add,smul_eq_mul] at ht
  exact sub_pos.mp (pos_of_mul_pos_right ht (inv_nonneg.mpr (le_of_lt ht')))

theorem second_rise (h : AtSecond F a) (h₀ : HasDerivAt F 0 0) (ha : 0 < σ*a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), σ * F 0 < σ * F t := by
  obtain ⟨D,hF,hD⟩ := h
  have hz : D 0 = 0 := hF.self_of_nhds.unique h₀
  have hi := right_rise hD ha
  rw [hz,mul_zero] at hi
  obtain ⟨ε,hε,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hi.and (hF.filter_mono nhdsWithin_le_nhds))
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt (fun t => σ * F t) (σ * D s) s := by
    apply HasDerivAt.const_mul
    rcases hs.1.eq_or_lt with e|e
    · rw [← e,hz]; exact h₀
    exact (hh (show s ∈ Ioo 0 ε from ⟨e,hs.2.trans_lt ht.2⟩)).2
  have hm : StrictMonoOn (fun t => σ * F t) (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    intro s hs
    rw [(hd s (interior_subset hs)).deriv]
    rw [interior_Icc] at hs
    exact (hh (show s ∈ Ioo 0 ε from ⟨hs.1,hs.2.trans ht.2⟩)).1
  exact hm (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1

end AncientKRF.Soliton
end
