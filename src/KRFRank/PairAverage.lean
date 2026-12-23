import KRFRank.MixedJacobi

/-! # Averaging the two contractions in the bisectional reaction -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 1400000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

variable {ι : Type*} [Fintype ι] (e : ι → V)
    (hp : ∀ L N : V →ₗ[ℝ] ℝ, ∑ i, L (J (e i)) * N (J (e i)) = ∑ i, L (e i) * N (e i))

include hp

theorem both_turn (A B : V → V →ₗ[ℝ] ℝ)
    (ha : ∀ x y, A x y = A y x) (hb : ∀ x y, B x y = B y x) :
    (∑ i, ∑ j, A (J (e i)) (J (e j)) * B (J (e i)) (J (e j))) =
    ∑ i, ∑ j, A (e i) (e j) * B (e i) (e j) := by
  simp_rw [hp]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j => A (e i) (e j) * B (e i) (e j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [ha _ (e i),hb _ (e i),hp]

theorem cross_turn (hj : ∀ x, J (J x) = -x) (L N : V →ₗ[ℝ] ℝ) :
    (∑ i, L (J (e i)) * N (e i)) = -∑ i, L (e i) * N (J (e i)) := by
  have he := hp L (N.comp J)
  simp only [LinearMap.comp_apply,hj,map_neg,mul_neg,Finset.sum_neg_distrib] at he
  linarith only [he]

theorem row_average (hj : ∀ x, J (J x) = -x)
    (A B C : V → V →ₗ[ℝ] ℝ) (z : V) :
    (∑ j, (A z (J (e j)) * B z (J (e j)) - A z (J (e j)) * B (J z) (e j) +
       (C z (e j) * C (J z) (J (e j)) - C z (J (e j)) * C (J z) (e j)))) =
    ∑ j, (A z (e j) * (B z (e j) + B (J z) (J (e j))) +
       2 * (C z (e j) * C (J z) (J (e j)))) := by
  simp only [mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    hp,cross_turn e hp hj]
  ring

theorem product_average (A B : V → V →ₗ[ℝ] ℝ)
    (ha : ∀ x y, A x y = A y x) (hb : ∀ x y, B x y = B y x)
    (hJ : ∀ x y, B (J x) (J y) = B x y) :
    (∑ i, ∑ j, A (e i) (e j) * B (e i) (e j)) =
    ∑ i, ∑ j, (A (e i) (e j) + A (J (e i)) (J (e j))) * B (e i) (e j) / 2 := by
  have hh := both_turn e hp A B ha hb
  simp only [hJ] at hh
  simp only [add_mul,Finset.sum_add_distrib,div_eq_mul_inv,← Finset.sum_mul,hh]
  ring

end AncientKRF.KahlerIdentities
end
