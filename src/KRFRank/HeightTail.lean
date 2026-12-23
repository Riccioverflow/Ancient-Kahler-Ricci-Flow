import KRFRank.HeightPair

/-! # Joint estimates for the finite penalty -/
noncomputable section
open Set Filter Function
open scoped Topology

namespace AncientKRF.Soliton.Band
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X]

variable {D E : Orbit X} {ρ : ℝ} {z : X × X} {n m : ℕ}

namespace Window
variable (W : Window D) (V : Window E)


theorem total_bound (hρ : 0 < ρ) (hr : ρ ≤ W.width V)
    (hz : z ∈ W.near ρ ×ˢ V.near ρ) (n : ℕ) :
    -W.budget V ρ ≤ total D E n z := by
  have h₁ := W.bound (interior_subset hz.1.1) hz.1.2.le hρ (le_min_iff.mp hr).1 n
  have h₂ := V.bound (interior_subset hz.2.1) hz.2.2.le hρ (le_min_iff.mp hr).2 n
  unfold total budget
  linarith only [h₁,h₂]

theorem total_tail (hρ : 0 < ρ) (hr : ρ ≤ W.width V)
    (hz : z ∈ W.near ρ ×ˢ V.near ρ) (n j : ℕ) :
    -W.budget V ρ + (j:ℝ) * high D E n z ≤ total D E (n+j) z := by
  have h₁ := W.bound (interior_subset hz.1.1) hz.1.2.le hρ (le_min_iff.mp hr).1
  have h₂ := V.bound (interior_subset hz.2.1) hz.2.2.le hρ (le_min_iff.mp hr).2
  unfold total budget high
  rcases le_total (D.level n z.1) (E.level n z.2) with h|h
  · rw [max_eq_right h]
    linarith only [h₁ (n+j),h₂ n,E.tail n j z.2]
  rw [max_eq_left h]
  linarith only [h₂ (n+j),h₁ n,D.tail n j z.1]

theorem escape_pair (hr : ρ ≤ W.width V)
    (hz : shift D E m z ∈ W.near ρ ×ˢ V.near ρ) (he : z ∉ W.safe ×ˢ V.safe) :
    ∃ n, 0 < high D E n (shift D E m z) := by
  by_cases h : z.1 ∈ W.safe
  · obtain ⟨n,hn⟩ := V.escape (x := z.2) (m := m) (fun hy => he ⟨h,hy⟩)
      (interior_subset hz.2.1) ((neg_le_neg (le_min_iff.mp hr).2).trans hz.2.2.le)
    exact ⟨n,hn.trans_le (le_max_right _ _)⟩
  obtain ⟨n,hn⟩ := W.escape (x := z.1) (m := m) h (interior_subset hz.1.1)
    ((neg_le_neg (le_min_iff.mp hr).1).trans hz.1.2.le)
  exact ⟨n,hn.trans_le (le_max_left _ _)⟩

theorem total_future (hz : z ∈ W.safe ×ˢ V.safe) (m n : ℕ) :
    total D E n (shift D E m z) ≤ 0 :=
  add_nonpos (W.safe_price (W.safe_future hz.1 m) n) (V.safe_price (V.safe_future hz.2 m) n)

theorem trapped_pair (hr : ρ ≤ W.width V)
    (hz : z ∈ W.near ρ ×ˢ V.near ρ) (hn : high D E n z ≤ W.width V) :
    W.trapped n z.1 ∧ V.trapped n z.2 := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hr
  obtain ⟨ha,hb⟩ := le_min_iff.mp hn
  exact ⟨W.trap_of_level hz.1 h₁ (le_trans (le_max_left _ _) ha),
    V.trap_of_level hz.2 h₂ (le_trans (le_max_right _ _) hb)⟩


end Window
end AncientKRF.Soliton.Band
end
