import KRFRank.AntiTrace
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Effect of a scalar shift on the block trace -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 1400000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem shifted_trace (A B C : ι → ι → ℝ) (η : ℝ)
    (hp : 0 ≤ ∑ i, ∑ j, ((A i j + η * (if i = j then 1 else 0)) *
      (B i j + η * (if i = j then 1 else 0)) - C i j^2)) :
    -(η * ((∑ i, A i i) + ∑ i, B i i) + (Fintype.card ι:ℝ) * η^2) ≤
      ∑ i, ∑ j, (A i j * B i j - C i j^2) := by
  let D := fun i j => if i = j then (η * (A i i + B i i) + η^2) else 0
  have hq (i j) :
      (A i j + η * (if i = j then 1 else 0)) *
        (B i j + η * (if i = j then 1 else 0)) - C i j^2 =
      (A i j * B i j - C i j^2) + D i j := by
    by_cases h : i = j
    · subst j; simp only [D,ite_true]; ring
    simp [D,h]
  have hd (i) : ∑ j, D i j = η * (A i i + B i i) + η^2 := by simp [D]
  have ht : (∑ i, ∑ j, D i j) = η * ((∑ i, A i i) + ∑ i, B i i) + (Fintype.card ι:ℝ) * η^2 := by
    simp only [hd,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul]
  simp_rw [hq] at hp
  rw [← ht]
  apply neg_le_iff_add_nonneg.mpr
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,add_comm] using hp

end AncientKRF.KahlerIdentities
end
