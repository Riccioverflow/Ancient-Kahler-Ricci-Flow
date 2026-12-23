import KRFRank.HeightFloor

/-! # Escape from the constrained set is detected by a finite iterate -/
noncomputable section
open Set Filter Function
open scoped Topology

namespace AncientKRF.Soliton.Band
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X]

variable {D : Orbit X} {x : X} {n m : ℕ} {ρ : ℝ}

namespace Window
variable (W : Window D)


theorem safe_of_step (hx : D.atTime 1 x ∈ W.safe) : x ∈ W.safe := by
  have he : D.level 1 x ≤ 0 := W.safe_height hx
  intro n
  cases n with
  | zero =>
    rw [D.level_start,D.start]
    refine ⟨(D.ge x 1).trans he,fun h => W.backward _ ?_ h.le he⟩
    have ht := (hx 0).2
    rw [D.level_start,D.start] at ht
    exact ht (h.trans_le (D.ge x 1))
  | succ n =>
    rw [add_comm n,D.level_shift,D.shift]
    exact hx n

theorem safe_of_later (hx : D.atTime m x ∈ W.safe) : x ∈ W.safe := by
  induction m generalizing x with
  | zero => rwa [D.start] at hx
  | succ m ih =>
    rw [add_comm m,D.shift] at hx
    exact W.safe_of_step (ih hx)

theorem escape (hx : x ∉ W.safe) (hr : D.atTime m x ∈ W.region)
    (hu : -W.radius ≤ D.level m x) :
    ∃ n, 0 < D.level n (D.atTime m x) := by
  by_contra! h
  apply hx
  apply W.safe_of_later (m := m)
  exact fun n => ⟨h n,fun _ => W.propagate hr hu ((h n).trans W.positive.le)⟩

theorem safe_future (hx : x ∈ W.safe) (m : ℕ) : D.atTime m x ∈ W.safe := by
  intro n
  have ht := hx (m+n)
  rw [D.level_shift,D.shift] at ht
  exact ht


end Window
end AncientKRF.Soliton.Band
end
