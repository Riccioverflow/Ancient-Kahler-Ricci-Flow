import KRFRank.WeightProduct

/-! # Matching the exceptional phase in two paired spectra -/
noncomputable section
open Finset
namespace AncientKRF.Soliton.Newton
set_option maxHeartbeats 900000

variable {ι : Type*} [DecidableEq ι] {d : ι → ℝ} {s : ℕ → ℝ}

variable {V : Finset ι} {i j : ι}
open Classical



variable {a : ℝ}

theorem Paired.exceptional [Fintype ι] (hp : Paired d univ) {m : ℕ}
    (hm : Fintype.card ι = 2*(m+1)) (ha : (univ.filter fun k => d k = a).card = 2*m)
    (hi : d i ≠ a) (hj : d j ≠ a) : d j = d i := by
  obtain ⟨l,hl,hli⟩ := hp.other (mem_univ i)
  have hn : ((univ.erase i).erase l).card = 2*m := by
    rw [card_erase_of_mem hl,card_erase_of_mem (mem_univ i),card_univ]
    omega
  have hs : univ.filter (fun k => d k = a) ⊆ (univ.erase i).erase l := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    exact mem_erase.mpr ⟨fun h => hi (hli.symm.trans (h ▸ h₂ : d l = a)),
      mem_erase.mpr ⟨fun h => hi (h ▸ h₂),h₁⟩⟩
  have hh := eq_of_subset_of_card_le hs (hn.trans ha.symm).le
  by_cases h : j = i
  · rw [h]
  by_cases h' : j = l
  · rwa [h']
  have ht : j ∈ (univ.erase i).erase l := mem_erase.mpr ⟨h',mem_erase.mpr ⟨h,mem_univ _⟩⟩
  rw [← hh] at ht
  exact (hj (mem_filter.mp ht).2).elim

theorem paired_phase {x y t : ℝ} (h : Real.cos ((y-x)*t) = 1) :
    Real.cos (x*t) = 1 ↔ Real.cos (y*t) = 1 := by
  rw [sub_mul,Real.cos_sub] at h
  constructor
  · intro hx
    have hz : Real.sin (x*t) = 0 := by nlinarith [Real.sin_sq_add_cos_sq (x*t)]
    rwa [hx,hz,mul_one,mul_zero,add_zero] at h
  intro hy
  have hz : Real.sin (y*t) = 0 := by nlinarith [Real.sin_sq_add_cos_sq (y*t)]
  rwa [hy,hz,one_mul,zero_mul,add_zero] at h

theorem Paired.transfer [Fintype ι] {c : ι → ℝ} {b t : ℝ} {m : ℕ}
    (hp : Paired d univ) (hq : Paired c univ) (hm : Fintype.card ι = 2*(m+1)) (hv : 1 < m)
    (ha : (univ.filter fun k => d k = a).card = 2*m)
    (hb : (univ.filter fun k => c k = b).card = 2*m)
    (hi : d i ≠ a) (hj : c j ≠ b) (ρ : Equiv.Perm ι)
    (ht : ∀ k, Real.cos ((c (ρ k) - d k)*t) = 1)
    (hh : Real.cos (d i*t) = 1) : Real.cos (c j*t) = 1 := by
  have hl : ∃ k, d k = a ∧ c (ρ k) = b := by
    by_contra! hn
    let S := (univ.filter fun k => d k = a).map ρ.toEmbedding
    let T := univ.filter fun k => c k = b
    have hd : Disjoint S T := by
      apply disjoint_left.mpr
      intro l h₁ h₂
      obtain ⟨k,hk,rfl⟩ := mem_map.mp h₁
      exact hn k (mem_filter.mp hk).2 (mem_filter.mp h₂).2
    have he := card_le_univ (S ∪ T)
    rw [card_union_of_disjoint hd,card_map,ha,hb,hm] at he
    omega
  obtain ⟨k,hk,hk'⟩ := hl
  have hc := (paired_phase (ht i)).mp hh
  by_cases h : c (ρ i) = b
  · rw [h] at hc
    have hh' := paired_phase (ht k)
    rw [hk,hk'] at hh'
    obtain ⟨l,rfl⟩ := ρ.surjective j
    apply (paired_phase (ht l)).mp
    by_cases he : d l = a
    · rwa [he,hh']
    rwa [hp.exceptional hm ha hi he]
  rwa [hq.exceptional hm hb h hj]

end AncientKRF.Soliton.Newton
end
