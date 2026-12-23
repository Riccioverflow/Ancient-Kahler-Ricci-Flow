import KRFHarnack.Block

/-! # Moving the complex structure through real contractions. -/
noncomputable section
namespace AncientKRF.Harnack
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {ι : Type*} [Fintype ι]

def contract (e : ι → V) (A B : Form V) : ℝ :=
  ∑ i, ∑ j, A (e i) (e j) * B (e i) (e j)

def leftJ (J : V →ₗ[ℝ] V) (A : Form V) : Form V := A.comp J
def rightJ (J : V →ₗ[ℝ] V) (A : Form V) : Form V := A.compl₂ J
def twist (J : V →ₗ[ℝ] V) (A : Form V) : Form V := A.compl₁₂ J J

theorem twist_twice {J : V →ₗ[ℝ] V} (j : ∀ x, J (J x) = -x) (A : Form V) :
    twist J (twist J A) = A := by
  ext x y
  change A (J (J x)) (J (J y)) = A x y
  simp [j]

theorem contract_add_left (e : ι → V) (A B C : Form V) :
    contract e (A + B) C = contract e A C + contract e B C := by
  simp [contract,add_mul,Finset.sum_add_distrib]

theorem contract_add_right (e : ι → V) (A B C : Form V) :
    contract e A (B + C) = contract e A B + contract e A C := by
  simp [contract,mul_add,Finset.sum_add_distrib]

theorem contract_sub_left (e : ι → V) (A B C : Form V) :
    contract e (A - B) C = contract e A C - contract e B C := by
  simp [contract,sub_mul,Finset.sum_sub_distrib]

theorem contract_sub_right (e : ι → V) (A B C : Form V) :
    contract e A (B - C) = contract e A B - contract e A C := by
  simp [contract,mul_sub,Finset.sum_sub_distrib]

def SkewFrame (e : ι → V) (J : V →ₗ[ℝ] V) : Prop :=
  ∀ f g : V →ₗ[ℝ] ℝ, (∑ i, f (J (e i)) * g (e i)) = -∑ i, f (e i) * g (J (e i))

variable {e : ι → V} {J : V →ₗ[ℝ] V}

theorem SkewFrame.left (h : SkewFrame e J) (A B : Form V) :
    contract e (leftJ J A) B = -contract e A (leftJ J B) := by
  unfold contract
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j => A (e i) (e j) * leftJ J B (e i) (e j)),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ => h (A.flip (e j)) (B.flip (e j)))

theorem SkewFrame.right (h : SkewFrame e J) (A B : Form V) :
    contract e (rightJ J A) B = -contract e A (rightJ J B) := by
  unfold contract
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => h (A (e i)) (B (e i)))

theorem SkewFrame.both (h : SkewFrame e J) (A B : Form V) :
    contract e (twist J A) B = contract e A (twist J B) := by
  change contract e (leftJ J (rightJ J A)) B = _
  rw [h.left,h.right,neg_neg]
  rfl

theorem SkewFrame.cross (h : SkewFrame e J) (C : Form V) :
    contract e (leftJ J C) (leftJ J C).flip = -contract e C (twist J C.flip) :=
  h.left C (leftJ J C).flip

end AncientKRF.Harnack
