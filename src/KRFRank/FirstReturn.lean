import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # First return to zero for a concave speed with bounded primitive -/
open Set Filter
open scoped Topology

namespace AncientKRF.Soliton

theorem small_derivative {F z : ℝ → ℝ} {B c : ℝ} (hd : ∀ s, HasDerivAt F (z s) s)
    (hb : ∀ s > 0, F s ≤ B) (hc : 0 < c) {a : ℝ} (ha : 0 < a) :
    ∃ s > a, z s < c := by
  let b := a + (B - F a + 1)/c
  have h : a < b := lt_add_of_pos_right _ (div_pos (by linarith only [hb a ha]) hc)
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope F z h
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  refine ⟨s,hs.1,?_⟩
  rw [he,div_lt_iff₀ (sub_pos.mpr h)]
  have he' : c * (b - a) = B - F a + 1 := by
    dsimp [b]
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hc.ne']
  linarith only [he',hb b (ha.trans h)]

theorem return_zero {F z w : ℝ → ℝ} {B : ℝ}
    (hf : ∀ s, HasDerivAt F (z s) s) (hb : ∀ s > 0, F s ≤ B)
    (hz : ∀ s, HasDerivAt z (w s) s) (hw : Continuous w)
    (hz₀ : z 0 = 0) (hw₀ : 0 < w 0)
    (hneg : ∀ s > 0, 0 < z s → deriv w s < 0) :
    ∃ b > 0, z b = 0 ∧ w b < 0 ∧ ∀ t ∈ Ioo 0 b, 0 < z t := by
  have hc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  have hdec {b : ℝ} (h : ∀ t ∈ Ioo 0 b, 0 < z t) : StrictAntiOn w (Icc 0 b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hw.continuousOn
    rw [interior_Icc]
    exact fun t ht => hneg t ht.1 (h t ht)
  have hex : ∃ s > 0, z s ≤ 0 := by
    by_contra! h
    obtain ⟨u,hu,hu'⟩ := small_derivative hf hb (h 1 one_pos) one_pos
    obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope z w hu hc.continuousOn (fun t _ => hz t)
    have hv₀ := one_pos.trans hv.1
    have hn : w v < 0 := hv'.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr hu') (sub_pos.mpr hu))
    obtain ⟨s,hs,hs'⟩ := small_derivative (F := fun t => -z t) (z := fun t => -w t)
      (fun t => (hz t).neg) (B := 0) (fun t ht => neg_nonpos.mpr (h t ht).le) (neg_pos.mpr hn) hv₀
    have he : w s < w v := hdec (b := s) (fun t ht => h t ht.1)
      ⟨hv₀.le,hs.le⟩ (right_mem_Icc.mpr (hv₀.trans hs).le) hs
    exact (not_lt_of_ge (neg_le_neg he.le)) hs'
  obtain ⟨s,hs,hs'⟩ := hex
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hw.continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds hw₀))
  have hpos (t : ℝ) (ht : 0 < t) (ht' : t ≤ δ) : 0 < z t := by
    obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope z w ht hc.continuousOn (fun u _ => hz u)
    have he : 0 < w v := hsub (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hv.1]
      exact hv.2.trans_le ht')
    rw [hv',hz₀,sub_zero,sub_zero] at he
    simpa using (lt_div_iff₀ ht).mp he
  have hδs : δ < s := lt_of_not_ge fun h => hs'.not_gt (hpos s hs h)
  have hcomp : IsCompact (Icc δ s ∩ {t | z t ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  obtain ⟨b,⟨h₁,h₂⟩,hmin⟩ := hcomp.exists_isMinOn
    ⟨s,right_mem_Icc.mpr hδs.le,hs'⟩ continuousOn_id
  have hb₀ : 0 < b := hδ.trans_le h₁.1
  have hp (t : ℝ) (ht : t ∈ Ioo 0 b) : 0 < z t := by
    rcases le_or_gt t δ with h | h
    · exact hpos t ht.1 h
    exact lt_of_not_ge fun ht' => ht.2.not_ge (hmin ⟨⟨h.le,ht.2.le.trans h₁.2⟩,ht'⟩)
  have he : z b = 0 := by
    refine le_antisymm h₂ ?_
    exact closure_minimal (s := Ioo 0 b) (t := {t | 0 ≤ z t})
      (fun t ht => (hp t ht).le) (isClosed_le continuous_const hc)
      (by rw [closure_Ioo hb₀.ne]; exact right_mem_Icc.mpr hb₀.le)
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope z w hb₀ hc.continuousOn (fun t _ => hz t)
  rw [he,hz₀,sub_self,zero_div] at hv'
  exact ⟨b,hb₀,he,(hdec hp (Ioo_subset_Icc_self hv) (right_mem_Icc.mpr hb₀.le) hv.2).trans_eq hv',hp⟩

end AncientKRF.Soliton
