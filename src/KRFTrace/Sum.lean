import KRFTrace.Sigma
noncomputable section
namespace AncientKRF.Harnack.Data
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.RicciFlow
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (D : Data V)
  {ι : Type*} [Fintype ι] {e : ι → V} {x y : V} {X Y : ι → ℝ}

theorem cyclic_sum (f : ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ j, ∑ k, ∑ i, f j k i := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem traced (e : ι → V) {X : ι → ι → ℝ}
    (hx : ∀ i, Represents e (X i) (e i)) (hy : Represents e Y y) :
    (∑ i, D.exactBlock e (X i) Y) =
    2 * (∑ j, ∑ k, (∑ i, D.K (e i) (e j) (e i) (e k)) * D.shiftM y (e j) (e k)) := by
  simp only [D.exact_eval (hx _) hy,reaction,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  have a : 2 * (∑ i, contract e (D.shiftP y (e i)) (D.shiftP y (e i)).flip) =
      ∑ i, ∑ j, ∑ k, D.shiftP y (e j) (e k) (e i) ^ 2 := by
    rw [cyclic_sum (fun j k i => D.shiftP y (e j) (e k) (e i) ^ 2)]
    exact (D.shift y).cancel_mixed e
  rw [a,sub_add_cancel]
  simp only [contract,Finset.sum_mul]
  exact congrArg (2 * ·)
    (cyclic_sum (fun j k i => D.K (e i) (e j) (e i) (e k) * D.shiftM y (e j) (e k)))

theorem traced_diagonal [DecidableEq ι] (e : ι → V) {X : ι → ι → ℝ}
    (hx : ∀ i, Represents e (X i) (e i)) (hy : Represents e Y y)
    {l : ι → ℝ} (hl : ∀ j k, (∑ i, D.K (e i) (e j) (e i) (e k)) =
      if j = k then l j else 0) :
    (∑ i, D.exactBlock e (X i) Y) = 2 * ∑ j, l j * D.test (e j) y := by
  rw [D.traced e hx hy]
  simp only [hl,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [shiftM_apply,test]
  ring


end AncientKRF.Harnack.Data
