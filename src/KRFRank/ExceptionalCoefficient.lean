import KRFRank.NewtonDeterminant

/-! # Last Newton coefficient with one exceptional complex weight -/
noncomputable section
open Finset
namespace AncientKRF.Soliton.Newton
set_option maxHeartbeats 650000

variable {ι : Type*} [DecidableEq ι] {d : ι → ℝ} {s : ℕ → ℝ}

variable {V : Finset ι} {i j : ι}
open Classical



variable {a : ℝ}

theorem TraceOn.single_weight (h : TraceOn d s V) (hp : Paired d V) (m : ℕ)
    (hm : V.card = 2*m) (ha : ∀ i ∈ V, d i = a) : s m = a^m := by
  induction m generalizing V s with
  | zero => rw [h.first,pow_zero]
  | succ m ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < V.card by omega)
    obtain ⟨j,hj,hji⟩ := hp.other hi
    have ht := h.erase hi hj hji
    have he := hp.erase hi hj hji
    have hn : ((V.erase i).erase j).card = 2*m := by
      rw [card_erase_of_mem hj,card_erase_of_mem hi]
      omega
    have hl := ht.vanish he (m+1) (by omega)
    rw [remove_succ] at hl
    rw [sub_eq_zero.mp hl,ih ht he hn (fun k hk =>
      ha k (mem_of_mem_erase (mem_of_mem_erase hk))),ha i hi,pow_succ']
    
theorem TraceOn.exceptional (h : TraceOn d s V) (hp : Paired d V) {m : ℕ}
    (hm : V.card = 2*(m+1)) (ha : (V.filter fun k => d k = a).card = 2*m)
    (hi : i ∈ V) (hne : d i ≠ a) : s (m+1) = d i * a^m := by
  obtain ⟨j,hj,hji⟩ := hp.other hi
  have ht := h.erase hi hj hji
  have he := hp.erase hi hj hji
  have hn : ((V.erase i).erase j).card = 2*m := by
    rw [card_erase_of_mem hj,card_erase_of_mem hi]
    omega
  have hs : V.filter (fun k => d k = a) ⊆ (V.erase i).erase j := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    exact mem_erase.mpr ⟨fun h => hne (hji.symm.trans (h ▸ h₂ : d j = a)),
      mem_erase.mpr ⟨fun h => hne (h ▸ h₂),h₁⟩⟩
  have hh := eq_of_subset_of_card_le hs (hn.trans ha.symm).le
  have hl := ht.vanish he (m+1) (by omega)
  rw [remove_succ] at hl
  rw [sub_eq_zero.mp hl,ht.single_weight he m hn (fun k hk =>
    (mem_filter.mp (show k ∈ V.filter (fun z => d z = a) by rwa [hh])).2)]

end AncientKRF.Soliton.Newton
end
