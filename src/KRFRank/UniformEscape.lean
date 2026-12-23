import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A uniform finite escape time on a compact set -/
noncomputable section
open Set Filter Function
open scoped Topology

namespace AncientKRF.Soliton.Band
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X]


theorem uniform_escape {K : Set X} (hc : IsCompact K)
    (u : ℕ → X → ℝ) (hu : ∀ n, Continuous (u n))
    (hmono : ∀ x, Monotone (fun n => u n x))
    (h : ∀ x ∈ K, ∃ n, 0 < u n x) (a : ℝ) :
    ∃ n : ℕ, ∀ x ∈ K, a < (n:ℝ) * u n x ∧ 0 < u n x := by
  let V (n : ℕ) := {x | a < (n:ℝ) * u n x ∧ 0 < u n x}
  have ho (n : ℕ) : IsOpen (V n) :=
    (isOpen_lt (continuous_const (y := a)) ((continuous_const (y := (n:ℝ))).mul (hu n))).inter
      (isOpen_lt (continuous_const (y := (0:ℝ))) (hu n))
  have hm : Monotone V := by
    intro i j hij x hx
    have hle : u i x ≤ u j x := hmono x hij
    exact ⟨hx.1.trans_le (mul_le_mul (Nat.cast_le.mpr hij) hle hx.2.le
      (Nat.cast_nonneg _)),hx.2.trans_le hle⟩
  have hsub : K ⊆ ⋃ n, V n := by
    intro x hx
    obtain ⟨i,hi⟩ := h x hx
    obtain ⟨j,hj⟩ := exists_nat_gt (a / u i x)
    have hle : u i x ≤ u (max i j) x := hmono x (le_max_left _ _)
    exact mem_iUnion.mpr ⟨max i j,((div_lt_iff₀ hi).mp hj).trans_le
      (mul_le_mul (Nat.cast_le.mpr (le_max_right _ _)) hle hi.le (Nat.cast_nonneg _)),
      hi.trans_le hle⟩
  exact hc.elim_directed_cover V ho hsub hm.directed_le


end AncientKRF.Soliton.Band
end
