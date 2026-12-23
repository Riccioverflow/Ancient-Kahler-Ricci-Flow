import KRFRank.FlowCost

/-! # A discrete height and its accumulated cost -/
noncomputable section
open Set Filter Function
open scoped Topology

namespace AncientKRF.Soliton.Band
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X]


/-- The time parameter is sampled at integers. The one-step cost may still be
an integral over the entire unit time interval. -/
structure Orbit (X : Type*) [TopologicalSpace X] where
  atTime : ℕ → X → X
  height : X → ℝ
  price : ℕ → X → ℝ
  start : atTime 0 = id
  shift : ∀ i j, atTime (i+j) = atTime j ∘ atTime i
  add : ∀ i j x, price (i+j) x = price i x + price j (atTime i x)
  mono : ∀ x, Monotone (fun i => height (atTime i x))
  lower : ∀ n x, n * height x ≤ price n x
  upper : ∀ n x, price n x ≤ n * height (atTime n x)
  map_cont : ∀ n, Continuous (atTime n)
  value_cont : Continuous height
  cost_cont : ∀ n, Continuous (price n)

namespace Orbit
variable (D : Orbit X)

def level (i : ℕ) (x : X) := D.height (D.atTime i x)

theorem level_cont (i : ℕ) : Continuous (D.level i) :=
  D.value_cont.comp (D.map_cont i)

@[simp] theorem level_start (x : X) : D.level 0 x = D.height x := by
  rw [level,D.start]
  rfl

theorem level_shift (i j : ℕ) (x : X) :
    D.level (i+j) x = D.level j (D.atTime i x) := by
  rw [level,D.shift]
  rfl

theorem level_mono (x : X) {i j : ℕ} (h : i ≤ j) : D.level i x ≤ D.level j x :=
  D.mono x h

theorem ge (x : X) (i : ℕ) : D.height x ≤ D.level i x := by
  rw [← D.level_start x]
  exact D.level_mono x (Nat.zero_le i)

theorem price_zero (x : X) : D.price 0 x = 0 := by
  have hu := D.upper 0 x
  have hl := D.lower 0 x
  simp only [Nat.cast_zero,zero_mul] at hu hl
  exact hu.antisymm hl

theorem step (n : ℕ) (x : X) : D.price n x + D.level n x ≤ D.price (n+1) x := by
  rw [D.add]
  exact add_le_add_right (by simpa [level] using D.lower 1 (D.atTime n x)) _

theorem tail (n m : ℕ) (x : X) :
    D.price n x + (m:ℝ) * D.level n x ≤ D.price (n+m) x := by
  rw [D.add]
  exact add_le_add_right (D.lower m _) _

end Orbit


end AncientKRF.Soliton.Band
end
