import KRFBarrier.Hessian

/-! # The trace cost of adding scalar diagonal terms to the two Hessian blocks. -/
noncomputable section
namespace AncientKRF.Harnack
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]

def tr (e : ι → V) (A : Form V) : ℝ := ∑ i, A (e i) (e i)

variable {e : ι → V} {g : Form V} [DecidableEq ι]

theorem orth_contract_left (he : ∀ i j, g (e i) (e j) = if i = j then 1 else 0)
    (r : ℝ) (A : Form V) : contract e (r • g) A = r * tr e A := by
  simp [contract,tr,LinearMap.smul_apply,he,ite_mul,Finset.mul_sum]

theorem orth_contract_right (he : ∀ i j, g (e i) (e j) = if i = j then 1 else 0)
    (A : Form V) (r : ℝ) : contract e A (r • g) = r * tr e A := by
  rw [← orth_contract_left he]
  unfold contract
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem add_diagonal (he : ∀ i j, g (e i) (e j) = if i = j then 1 else 0)
    (A B C : Form V) (r s : ℝ) :
    difference e (A+r • g) (B+s • g) C =
      difference e A B C + r * tr e B + s * tr e A + Fintype.card ι * r * s := by
  unfold difference
  rw [contract_add_left,contract_add_right,contract_add_right,
    orth_contract_right he,orth_contract_left he,orth_contract_left he]
  have eq : tr e (s • g) = Fintype.card ι * s := by simp [tr,he]
  rw [eq]
  ring

theorem diagonal_bound (he : ∀ i j, g (e i) (e j) = if i = j then 1 else 0)
    (sg : ∀ x y, g x y = g y x)
    (A B C : Form V) (r s : ℝ) (ha : ∀ x y, A x y = A y x) (hb : ∀ x y, B x y = B y x)
    (pos : ∀ v u, 0 ≤ (A+r • g) v v + (B+s • g) u u + 2 * C v u) :
    0 ≤ difference e A B C + r * tr e B + s * tr e A + Fintype.card ι * r * s := by
  rw [← add_diagonal he]
  refine difference_nonneg _ _ _ _ ?_ ?_ pos
  · intro x y
    simp only [LinearMap.add_apply,LinearMap.smul_apply,ha x y,sg x y]
  · intro x y
    simp only [LinearMap.add_apply,LinearMap.smul_apply,hb x y,sg x y]

end AncientKRF.Harnack
