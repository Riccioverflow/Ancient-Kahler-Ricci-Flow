import KRFHarnack.Entries
import KRFHarnack.Reindex
import KRFHarnack.Reaction
import DifferentialGeometry.Analysis.Spectral.BlockReaction

/-! # The exact Hamilton block reaction on a simple tester. -/
noncomputable section
namespace AncientKRF.Harnack
open DifferentialGeometry.Analysis.Spectral

variable {ι : Type*} [Fintype ι]

theorem symmetric_sum {f g : ι → ι → ℝ}
    (h : ∀ i j, f i j + f j i = g i j + g j i) :
    (∑ i, ∑ j, f i j) = ∑ i, ∑ j, g i j := by
  have a : (∑ i, ∑ j, (f i j + f j i)) = ∑ i, ∑ j, (g i j + g j i) := by
    simp_rw [h]
  simp only [Finset.sum_add_distrib] at a
  have b : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  have c : (∑ i, ∑ j, g j i) = ∑ i, ∑ j, g i j := Finset.sum_comm
  linarith

namespace Data
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (D : Data V)
  {e : ι → V} {x y : V} {X Y : ι → ℝ}

def hJ (e : ι → V) (X Y : ι → ℝ) : ℝ :=
  hamiltonBlockJ
    (fun i j k l => D.K (e i) (e j) (e k) (e l))
    (fun i j k => D.P (e i) (e j) (e k))
    (fun i j => D.M (e i) (e j)) (wedge X Y) X

set_option maxHeartbeats 1100000 in
theorem hJ_eq (hx : Represents e X x) (hy : Represents e Y y) :
    D.hJ e X Y = reaction e (D.shiftM y) (D.B x) (D.shiftP y x) := by
  unfold hJ hamiltonBlockJ reaction contract
  rw [pull_two,pull_two (fun a b c d => D.P (e a) (e c) (e d) *
    D.P (e b) (e d) (e c) * X a * X b),pull_three,pull_four]
  simp_rw [D.km hx, D.pp hx, D.kp hx hy, D.kk hx hy]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply symmetric_sum
  intro i j
  simp only [LinearMap.flip_apply,shiftP_apply,shiftM_apply]
  rw [D.B_symm x (e j) (e i),D.B_symm y (e j) (e i)]
  have t (p q : V) : D.K p y q y = D.B y p q := by
    change D.K p y q y = D.K y p y q
    rw [D.skew p y, D.last_skew y p q y,neg_neg]
  rw [t,t,D.B_symm y (e j) (e i)]
  ring

end Data
end AncientKRF.Harnack
