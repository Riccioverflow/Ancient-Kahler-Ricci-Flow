import KRFRank.HolPolar

/-! # Finite averaging of a nonnegative holomorphic sectional quartic

The four directions ±y and ±Jy cancel the linear and cubic terms. Iterating
over a finite family relates the values on its lines to the double trace.
-/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 1400000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

include h

theorem subtract_tensor {U : V → V → V → V → ℝ} (k : KahlerIdentities U J) :
    KahlerIdentities (fun a b c d => T a b c d - U a b c d) J := by
  refine ⟨h.square,?_,?_,?_,?_,?_⟩
  · intro x y z u v
    rw [h.add,k.add]
    ring
  · intro x y z w
    rw [h.skew x y,k.skew x y]
    ring
  · intro x y z w
    rw [h.pair x y,k.pair x y]
  · intro x y z w
    linarith only [h.cyclic x y z w,k.cyclic x y z w]
  intro x y z w
  rw [h.invariant,k.invariant]

theorem b_opposite_sum {ι : Type*} (b : ι → V) (s : Finset ι) (x y : V) :
    (∑ j ∈ s, bisec T J (x+y) (b j)) + (∑ j ∈ s, bisec T J (x-y) (b j)) =
      2 * (∑ j ∈ s, bisec T J x (b j)) + 2 * (∑ j ∈ s, bisec T J y (b j)) := by
  rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [h.b_add,h.b_sub]; ring

theorem hol_trace_lower {ι : Type*} (b : ι → V)
    (hp : ∀ x, 0 ≤ bisec T J x x) (s : Finset ι) (x : V) :
    ∑ i ∈ s, bisec T J (b i) (b i) ≤ bisec T J x x +
      4 * (∑ i ∈ s, bisec T J x (b i)) +
      2 * (∑ i ∈ s, ∑ j ∈ s, bisec T J (b i) (b j)) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simpa using hp x
  | @insert i s hi ih =>
    have hm := h.b_opposite_sum b s x (J (b i))
    simp only [h.b_J] at hm
    simp only [Finset.sum_insert hi,Finset.sum_add_distrib,h.b_symm _ (b i)]
    linarith only [h.b_symm x (b i),h.hol_average x (b i),h.b_opposite_sum b s x (b i),hm,
      ih (x+b i),ih (x-b i),ih (x+J (b i)),ih (x-J (b i))]

theorem hol_zero_of_trace {ι : Type*} [Fintype ι] (b : ι → V)
    (hp : ∀ x, 0 ≤ bisec T J x x)
    (ht : ∀ i, ∑ j, bisec T J (b i) (b j) ≤ 0) (i : ι) :
    bisec T J (b i) (b i) = 0 := by
  have h₀ (z : V) : bisec T J 0 z = 0 := by
    have he := h.add 0 0 (J 0) z (J z)
    rw [zero_add] at he
    unfold bisec
    linarith only [he]
  have hl := h.hol_trace_lower b hp Finset.univ 0
  simp only [h₀,Finset.sum_const_zero,mul_zero,zero_add] at hl
  have ha := Finset.single_le_sum (f := fun j => bisec T J (b j) (b j))
    (fun j _ => hp (b j)) (Finset.mem_univ i)
  exact (ha.trans (hl.trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (Finset.sum_nonpos fun j _ => ht j)))).antisymm (hp (b i))

end AncientKRF.KahlerIdentities
end
