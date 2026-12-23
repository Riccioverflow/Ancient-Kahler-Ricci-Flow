import KRFRank.PairedEnds

/-! # Matching to an extremum with all but one complex speed minimal -/
noncomputable section
open Finset
namespace AncientKRF.Soliton
set_option maxHeartbeats 600000

variable {ι : Type*} [Fintype ι] {a b s : ℝ} {c d : ι → ℝ}

theorem least_matching (ρ : Equiv.Perm ι) (hs : s ≠ 0) (ha : a ≠ 0)
    (hb : s*b ≤ s*a) (hb' : s*b < 0)
    (hi : ∃ i, c i = s)
    (hl : ∀ i, |a| ≤ |c i|) (hu : ∀ i, s*c i ≤ s^2)
    (hc : 2 ≤ (univ.filter (fun i => c i = b)).card)
    (hd : (univ.filter (fun i => d i = a)).card + 2 = Fintype.card ι)
    (hm : ∀ i, s*d (ρ i) < s*c i ∧ Real.cos ((d (ρ i)-c i)*(2*Real.pi/|s|)) = 1) :
    (univ.filter (fun i => c i = b)).card = 2 ∧ (∀ i, c i ≠ b → c i = s) := by
  classical
  let A := (univ.filter fun i => c i = b).map ρ.toEmbedding
  let B := univ.filter fun i => d i = a
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨i,hi',rfl⟩ := mem_map.mp hj
    have he : d (ρ i) = a := (mem_filter.mp hj').2
    have hh := (hm i).1
    rw [he,(mem_filter.mp hi').2] at hh
    exact hb.not_gt hh
  have he : A ∪ B = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint hdis]
    unfold A B
    rw [card_map]
    exact le_antisymm (by
      have hh := card_le_univ (A ∪ B)
      rw [card_union_of_disjoint hdis] at hh
      unfold A B at hh
      rwa [card_map] at hh) (by omega)
  constructor
  · have hcard := congrArg card he
    rw [card_union_of_disjoint hdis,card_univ] at hcard
    unfold A B at hcard
    rw [card_map] at hcard
    omega
  have hg (i) (hn : c i ≠ b) : d (ρ i) = a := by
    have hi' : ρ i ∈ A ∪ B := he.symm ▸ mem_univ _
    rcases Finset.mem_union.mp hi' with hh|hh
    · obtain ⟨j,hj,hji⟩ := mem_map.mp hh
      have hj' : j = i := ρ.injective hji
      exact (hn (hj' ▸ (mem_filter.mp hj).2)).elim
    exact (mem_filter.mp hh).2
  obtain ⟨i,hi⟩ := hi
  have hn : c i ≠ b := by
    intro e
    rw [← e,hi] at hb'
    exact (mul_self_nonneg _).not_gt hb'
  have h₀ := (hm i).2
  rw [hg i hn,hi] at h₀
  have hr := (Newton.paired_phase h₀).mp (angle_at_period (abs_pos.mpr hs) (.inr rfl)).1
  have ht := speed_bound (abs_pos.mpr hs) ha hr
  have ht' := hl i
  rw [hi] at ht'
  have hst := le_antisymm ht ht'
  have hh : -(s^2) ≤ s*a := by
    have h := neg_abs_le (s*a)
    rwa [abs_mul,← hst,← sq,sq_abs] at h
  intro j hj
  have hd' := spectral_drop hs (hm j).1 (hm j).2
  rw [hg j hj] at hd'
  have hp : 0 ≤ s*c j := by linarith only [hd',hh]
  have h₁ : s^2 ≤ s*c j := by
    rw [← abs_of_nonneg hp,abs_mul,← sq_abs,sq]
    exact mul_le_mul_of_nonneg_left (hst.le.trans (hl j)) (abs_nonneg _)
  exact mul_left_cancel₀ hs ((hu j).antisymm h₁ |>.trans (sq s))

end AncientKRF.Soliton
end
