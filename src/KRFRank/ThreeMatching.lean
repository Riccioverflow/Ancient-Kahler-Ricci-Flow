import KRFRank.ThreeValues
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Matching three complex weights from a permutation of six real directions -/
noncomputable section
namespace AncientKRF.Soliton
set_option maxHeartbeats 3000000
variable {t L B r : ℝ}

namespace Newton.ThreeValues
open Finset
variable {ι : Type*} [Fintype ι] {d e : ι → ℝ} {a b c u v w : ℝ} {R : ℝ → ℝ → Prop}

theorem rotate (h : ThreeValues d a b c) : ThreeValues d b c a := by
  intro F
  rw [h F]
  ring

theorem hit (h : ThreeValues d a b c) (k : ThreeValues e u v w)
    (hr : ∀ i, R (d i) (e i)) : R a u ∨ R a v ∨ R a w := by
  have hh : 0 < (univ.filter (fun i => d i = a)).card := by
    rw [h.count]
    simp only [ite_true]
    omega
  obtain ⟨i,hi⟩ := card_pos.mp hh
  have hu := hr i
  rw [(mem_filter.mp hi).2] at hu
  rcases k.mem i with h₁|h₁|h₁ <;> rw [h₁] at hu <;> tauto

theorem pair_hit (h : ThreeValues d a b c) (k : ThreeValues e u v w)
    (hr : ∀ i, R (d i) (e i)) : R a u ∨ R a v ∨ R b u ∨ R b v := by
  by_contra! hn
  let F := fun s : ℝ => if s = a ∨ s = b then (1:ℝ) else 0
  let G := fun s : ℝ => if s = u ∨ s = v then (0:ℝ) else 1
  have hi : ∑ i, F (d i) ≤ ∑ i, G (e i) := by
    refine sum_le_sum (fun i _ => ?_)
    have he := hr i
    unfold F G
    split_ifs <;> norm_num1
    grind
  rw [h F,k G] at hi
  simp only [F,G,true_or,or_true,ite_true] at hi
  split_ifs at hi <;> norm_num at hi

theorem match_three (h : ThreeValues d a b c) (k : ThreeValues e u v w)
    (hr : ∀ i, R (d i) (e i)) :
    R a u ∧ R b v ∧ R c w ∨
    R a u ∧ R b w ∧ R c v ∨
    R a v ∧ R b u ∧ R c w ∨
    R a v ∧ R b w ∧ R c u ∨
    R a w ∧ R b u ∧ R c v ∨
    R a w ∧ R b v ∧ R c u := by
  have h₁ := hit h k hr
  have h₂ := hit h.rotate k hr
  have h₃ := hit h.rotate.rotate k hr
  have h₄ := hit (R := fun y x => R x y) k h hr
  have h₅ := hit (R := fun y x => R x y) k.rotate h hr
  have h₆ := hit (R := fun y x => R x y) k.rotate.rotate h hr
  have p00 := pair_hit h k hr
  have p01 := pair_hit h k.rotate hr
  have p02 := pair_hit h k.rotate.rotate hr
  have p10 := pair_hit h.rotate k hr
  have p11 := pair_hit h.rotate k.rotate hr
  have p12 := pair_hit h.rotate k.rotate.rotate hr
  have p20 := pair_hit h.rotate.rotate k hr
  have p21 := pair_hit h.rotate.rotate k.rotate hr
  have p22 := pair_hit h.rotate.rotate k.rotate.rotate hr
  grind only

end Newton.ThreeValues

end AncientKRF.Soliton
end
