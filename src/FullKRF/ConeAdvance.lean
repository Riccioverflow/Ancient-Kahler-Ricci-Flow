import FullKRF.ConeCluster
import FullKRF.SimonsQCompact

/-! # Strict improvement of the asymptotic cone at every interior parameter -/
noncomputable section
namespace AncientKRF.Paper.Isotropic.Pinching
open Filter Set Topology Matrix
open scoped ComplexConjugate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Profile
variable {K : ℝ → Profile ι → Prop} {s b : ℝ}

theorem Criteria.extend_planes (h : Criteria K) (hs : 0 < s)
    (hn : Fintype.card ι * s ≤ 1) (hp : Planes K s) (hf : Floors K s) :
    ∀ᶠ t in 𝓝 s, Planes K t := by
  by_contra hh
  obtain ⟨t,ht,ht'⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hh).and_eventually (show ∀ᶠ r in 𝓝 s, 0 < r from Ioi_mem_nhds hs))
  choose r U hr hu z w hw hx hy using fun k : ℕ =>
    h.plane (t k) (ht' k).2 (ht' k).1 k
  have hr' : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun k => (hr k).le) tendsto_natCast_atTop_atTop
  have hw' (k) : (z k,w k) ∈ Simons.Reaction.planes ι := hw k
  obtain ⟨⟨a,c⟩,hac,φ,hφ,hac'⟩ := (Simons.Reaction.compact_planes ι).tendsto_subseq hw'
  obtain ⟨L,hL,hB⟩ := h.bound
  obtain ⟨V,ψ,hψ,hc⟩ := compact (U := U ∘ φ) hL fun k => hB _ _ (hu _)
  let σ := φ ∘ ψ
  have hσ : Tendsto σ atTop atTop := (hφ.comp hψ).tendsto_atTop
  have ha : Tendsto (z ∘ σ) atTop (𝓝 a) := (continuous_fst.tendsto (a,c)).comp (hac'.comp hψ.tendsto_atTop)
  have hb : Tendsto (w ∘ σ) atTop (𝓝 c) := (continuous_snd.tendsto (a,c)).comp (hac'.comp hψ.tendsto_atTop)
  have hv : Cluster K V := ⟨r ∘ σ,U ∘ σ,hr'.comp hσ,fun k => hu _,hc⟩
  have hz : V.plane s a c = 0 :=
    le_antisymm (le_of_tendsto (hc.plane (ht.comp hσ) ha hb)
      (.of_forall fun k => hx (σ k))) (hp _ hv _ _ hac)
  have hv' : V.speed s a c ≤ 0 :=
    le_of_tendsto (hc.speed (ht.comp hσ) ha hb) (.of_forall fun k => hy (σ k))
  have hzw : Ortho a c := hac
  rw [V.plane_eq s hzw] at hz
  exact hv'.not_gt (strict_reaction V.bianchi V.eins hs hn (by rw [V.trace]; norm_num)
    (by rw [V.trace,mul_one]; exact hf V hv) (hp.positive hv) hzw hz)

theorem Criteria.extend_floors (h : Criteria K) (hs : 0 < s)
    (hb : s < b) (hn : Fintype.card ι * b < 1) (hp : Planes K b) (hf : Floors K s) :
    ∀ᶠ t in 𝓝 s, Floors K t := by
  by_contra hh
  obtain ⟨t,ht,ht'⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hh).and_eventually (show ∀ᶠ r in 𝓝 s, 0 < r from Ioi_mem_nhds hs))
  choose r U hr hu i hx hy using fun k : ℕ =>
    h.eigen (t k) (ht' k).2 (ht' k).1 k
  have hr' : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun k => (hr k).le) tendsto_natCast_atTop_atTop
  have hz : ∃ᶠ k in atTop, ∃ j, i k = j := Frequently.of_forall fun k => ⟨_,rfl⟩
  obtain ⟨j,hj⟩ := frequently_exists.mp hz
  obtain ⟨φ,hφ,he⟩ := extraction_of_frequently_atTop hj
  obtain ⟨L,hL,hB⟩ := h.bound
  obtain ⟨V,ψ,hψ,hc⟩ := compact (U := U ∘ φ) hL fun k => hB _ _ (hu _)
  let σ := φ ∘ ψ
  have hσ : Tendsto σ atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hv : Cluster K V := ⟨r ∘ σ,U ∘ σ,hr'.comp hσ,fun k => hu _,hc⟩
  have he' (k) : i (σ k) = j := he (ψ k)
  have hv' : V.l j ≤ s := le_of_tendsto_of_tendsto (hc.eigen j) (ht.comp hσ)
    (.of_forall fun k => by rw [← he' k]; exact hx (σ k))
  have hd : V.drift s j ≤ 0 := le_of_tendsto (hc.drift (ht.comp hσ) j)
    (.of_forall fun k => by rw [← he' k]; exact hy (σ k))
  exact hb.not_ge (ricci_floor V.eins (hp.positive hv) hn (by rw [V.trace]; norm_num)
    (by rw [V.trace,mul_one]; exact hf V hv)
    (by rw [V.trace,mul_one]; exact hv'.antisymm (hf _ hv j)) (sub_nonpos.mp hd))

end Profile

end AncientKRF.Paper.Isotropic.Pinching
end
