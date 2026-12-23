import KRFRank.BisectionRow
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Averaging the Jacobi form over a unitary change of frame -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 1400000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

theorem reaction_average {ι : Type*} [Fintype ι] (e : ι → V)
    (hj : ∀ v, J (J v) = -v)
    (hp : ∀ L N : V →ₗ[ℝ] ℝ, ∑ i, L (J (e i)) * N (J (e i)) = ∑ i, L (e i) * N (e i))
    (S : V → V →ₗ[ℝ] ℝ) (hs : ∀ v w, S v w = S w v) :
    (∑ i, ∑ j, ((S (e i) (J (e j)))^2 - 2*S (e i) (J (e j))*S (J (e i)) (e j) +
      S (e i) (e j)*S (J (e i)) (J (e j)))) =
    ∑ i, ∑ j, ((S (e i) (e j) + S (J (e i)) (J (e j)))^2 -
      (S (e i) (e j) - S (J (e i)) (J (e j)))^2/2) := by
  have h₁ (v : V) : (∑ j, S v (J (e j)) ^ 2) = ∑ j, S v (e j) ^ 2 := by
    simp only [pow_two,hp]
  have h₂ (v : V) :
      (∑ j, S v (J (e j)) * S (J v) (e j)) = -∑ j, S v (e j) * S (J v) (J (e j)) := by
    have he := hp (S v) ((S (J v)).comp J)
    simp only [LinearMap.comp_apply,hj,map_neg,mul_neg,Finset.sum_neg_distrib] at he
    linarith only [he]
  have h₃ : (∑ i, ∑ j, S (J (e i)) (J (e j)) ^ 2) = ∑ i, ∑ j, S (e i) (e j) ^ 2 := by
    simp_rw [h₁]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp_rw [hs (J _) (e v),h₁]
  calc
    _ = ∑ i, ∑ j, ((S (e i) (e j))^2 + 3*(S (e i) (e j)*S (J (e i)) (J (e j)))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,h₁,h₂]
      ring
    _ = ∑ i, ∑ j, ((S (e i) (e j))^2 + 3*(S (e i) (e j)*S (J (e i)) (J (e j))) +
      (S (J (e i)) (J (e j))^2 - S (e i) (e j)^2)/2) := by
      simp only [Finset.sum_add_distrib,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,h₃,
        sub_self,zero_mul,add_zero]
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring


end AncientKRF.KahlerIdentities
end
