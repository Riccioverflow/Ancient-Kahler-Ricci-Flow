import FullKRF.ConeAdvance

/-! # Sharp asymptotic Ricci pinching from the two contact tests -/
noncomputable section
namespace AncientKRF.Paper.Isotropic.Pinching
open Filter Set Topology Matrix
open scoped ComplexConjugate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Profile
variable {K : ℝ → Profile ι → Prop} {s b : ℝ}

theorem Criteria.endpoint (h : Criteria K) (hn : 0 < (Fintype.card ι : ℝ))
    (hs : 0 < s) (hs' : (Fintype.card ι : ℝ) * s < 1)
    (hp : Planes K s) (hf : Floors K s) :
    Planes K (1 / Fintype.card ι) ∧ Floors K (1 / Fintype.card ι) := by
  let c := 1 / (Fintype.card ι : ℝ)
  have hlt (r : ℝ) : r < c ↔ (Fintype.card ι : ℝ) * r < 1 := by
    rw [mul_comm,← lt_div_iff₀ hn]
  let A := Icc s c ∩ ({r | Planes K r} ∩ {r | Floors K r})
  have hc : IsCompact A :=
    isCompact_Icc.inter_right ((closed_planes K).inter (closed_floors K))
  have ha : s ∈ A := ⟨⟨le_rfl,((hlt _).mpr hs').le⟩,hp,hf⟩
  obtain ⟨r,⟨hr,hp',hf'⟩,hmax⟩ := hc.exists_isMaxOn ⟨_,ha⟩ continuous_id.continuousOn
  rcases hr.2.eq_or_lt with he|hlt'
  · change Planes K c ∧ Floors K c
    exact he ▸ (show Planes K r ∧ Floors K r from ⟨hp',hf'⟩)
  have hr' := hs.trans_le hr.1
  have h₁ := h.extend_planes hr' ((hlt _).mp hlt').le hp' hf'
  have ho : ∀ᶠ q in 𝓝[>] r, q ∈ Ioo r c := Ioo_mem_nhdsGT hlt'
  obtain ⟨q,hq,hq'⟩ := (ho.and (h₁.filter_mono nhdsWithin_le_nhds)).exists
  have h₂ := h.extend_floors hr' hq.1 ((hlt _).mp hq.2) hq' hf'
  obtain ⟨p,hu,hv,hw⟩ := (ho.and ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists
  exact False.elim (hu.1.not_ge (hmax (show p ∈ A from
    ⟨⟨hr.1.trans hu.1.le,hu.2.le⟩,hv,hw⟩)))

theorem Criteria.eventual (h : Criteria K) (hf : Floors K s) (hb : b < s) :
    ∀ᶠ r in atTop, ∀ V, K r V → ∀ i, b ≤ V.l i := by
  by_contra hh
  obtain ⟨r,hr,hv⟩ := exists_seq_forall_of_frequently (not_eventually.mp hh)
  push Not at hv
  choose U hu i hi using hv
  have hz : ∃ᶠ k in atTop, ∃ j, i k = j := Frequently.of_forall fun k => ⟨_,rfl⟩
  obtain ⟨j,hj⟩ := frequently_exists.mp hz
  obtain ⟨φ,hφ,he⟩ := extraction_of_frequently_atTop hj
  obtain ⟨L,hL,hB⟩ := h.bound
  obtain ⟨V,ψ,hψ,hc⟩ := compact (U := U ∘ φ) hL fun k => hB _ _ (hu _)
  have hv' : Cluster K V := ⟨r ∘ (φ ∘ ψ),U ∘ (φ ∘ ψ),hr.comp (hφ.comp hψ).tendsto_atTop,
    fun k => hu _,hc⟩
  apply (hb.trans_le (hf V hv' j)).not_ge
  refine le_of_tendsto (hc.eigen j) (.of_forall fun k => ?_)
  rw [← he (ψ k)]
  exact (hi _).le

end Profile

end AncientKRF.Paper.Isotropic.Pinching
end
