import KRFRank.MiddleLinks

/-! # Counting weight spaces using two rotations -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF.Soliton
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]


variable {r t a b c : ℝ}

theorem second_transfer (ht : 0 < t) (hu : t < r) (hl : r < 2*t) (hn : 2*(r-t) ≠ t)
    (ha : a = r ∨ a = r-t) (hb : b = -r ∨ (-t ≤ b ∧ b ≤ 0)) (hc : 0 ≤ c ∧ c ≤ r)
    (h₁ : Real.cos ((b-a)*(2*Real.pi/t)) = 1)
    (h₂ : Real.cos ((c-b)*(2*Real.pi/r)) = 1) : c = 2*(r-t) := by
  have hh := (angle_at_period ht (.inr (abs_of_pos ht))).1
  have he : Real.cos ((b-(r-t))*(2*Real.pi/t)) = 1 := by
    rcases ha with ha|ha
    · rw [ha,show b-r = b-(r-t)-t by ring,cos_turn_diff hh] at h₁
      exact h₁
    rwa [ha] at h₁
  have h₃ : b = r-2*t := by
    rcases hb with hb|hb
    · rw [hb,show -r-(r-t) = -(2*(r-t))-t by ring,cos_turn_diff hh,neg_mul,Real.cos_neg] at he
      have hp : 0 < 2*(r-t) := by linarith
      rcases small_turn ht (by rw [abs_of_pos hp]; linarith : |2*(r-t)| < 2*t) he with h|h
      · exact (hp.ne' h).elim
      exact (hn ((abs_of_pos hp).symm.trans h)).elim
    have hj : b-(r-t) < 0 := by linarith
    have hk : |b-(r-t)| < 2*t := by rw [abs_of_neg hj]; linarith
    rcases small_turn ht hk he with h|h
    · exact (hj.ne h).elim
    rw [abs_of_neg hj] at h
    linarith
  have hp : 0 < c-b := by linarith
  have hk : |c-b| < 2*r := by rw [abs_of_pos hp]; linarith
  rcases small_turn (ht.trans hu) hk h₂ with h|h
  · exact (hp.ne' h).elim
  rw [abs_of_pos hp] at h
  linarith

open Finset

theorem transfer_count {α β : ι → ℝ} (ht : 0 < t) (hu : t < r) (hl : r < 2*t) (hn : 2*(r-t) ≠ t)
    (ha : ∀ i, 0 ≤ α i ∧ α i ≤ r) (hb : ∀ i, β i = -r ∨ (-t ≤ β i ∧ β i ≤ 0))
    (ρ τ : Equiv.Perm ι) (h₁ : ∀ i, Real.cos ((β (ρ i)-α i)*(2*Real.pi/t)) = 1)
    (h₂ : ∀ i, Real.cos ((α (τ i)-β i)*(2*Real.pi/r)) = 1) :
    (Finset.univ.filter (fun i => α i = r)).card + (Finset.univ.filter (fun i => α i = r-t)).card ≤
      (Finset.univ.filter (fun i => α i = 2*(r-t))).card := by
  classical
  have hd : Disjoint (Finset.univ.filter (fun i => α i = r))
      (Finset.univ.filter (fun i => α i = r-t)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    linarith only [ht,(mem_filter.mp hi).2,(mem_filter.mp hi').2]
  rw [← card_union_of_disjoint hd]
  apply Finset.card_le_card_of_injOn (ρ.trans τ) _ (ρ.trans τ).injective.injOn
  intro i hi
  have hh := (Finset.mem_union.mp hi).imp (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
  exact mem_filter.mpr ⟨mem_univ _,second_transfer ht hu hl hn hh (hb _) (ha _) (h₁ i) (h₂ _)⟩


end AncientKRF.Soliton
end
