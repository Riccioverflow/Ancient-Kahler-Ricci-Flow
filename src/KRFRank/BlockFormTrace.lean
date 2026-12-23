import KRFRank.BlockPairTrace

/-! # Trace estimate for the restrictions of symmetric bilinear forms to a finite family -/
noncomputable section
namespace AncientKRF.KahlerIdentities
open Matrix
set_option maxHeartbeats 950000

variable {ι : Type*} [Fintype ι]


variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : ι → V) (A B C : V → V →ₗ[ℝ] ℝ)

theorem pair_double_sum (ha : ∀ a b, A a b = A b a) (x y : ι → ℝ) :
    (∑ i, ∑ j, A (e i) (e j) * (x i * y j)) =
      A (∑ i, x i • e i) (∑ j, y j • e j) := by
  rw [ha (∑ i, x i • e i),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,ha (∑ j, y j • e j),map_sum,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul]; ring

theorem block_form_trace (ha : ∀ a b, A a b = A b a) (hb : ∀ a b, B a b = B b a)
    (hc : ∀ a b, C a b = C b a) (hp : ∀ a b, 0 ≤ A a a + B b b - 2 * C a b) :
    0 ≤ ∑ i, ∑ j, (A (e i) (e j) * B (e i) (e j) - C (e i) (e j)^2) := by
  have hh : ∀ x y : ι → ℝ, 0 ≤ blockValue (fun i j => A (e i) (e j))
      (fun i j => B (e i) (e j)) (fun i j => -C (e i) (e j)) x y := by
    intro x y
    simp only [blockValue,mul_add,neg_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib,
      pair_double_sum e A ha,pair_double_sum e B hb,pair_double_sum e C hc]
    rw [hc (∑ i, y i • e i)]
    linarith only [hp (∑ i, x i • e i) (∑ i, y i • e i)]
  simpa only [neg_sq] using block_trace (fun i j => ha (e i) (e j))
    (fun i j => hb (e i) (e j)) (fun i j => congrArg Neg.neg (hc (e i) (e j))) hh

end AncientKRF.KahlerIdentities
end
