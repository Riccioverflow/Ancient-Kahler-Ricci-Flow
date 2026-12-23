import KRFHarnack.Rotate

/-! # The two real directions in the nonsquare part of the reaction. -/
noncomputable section
namespace AncientKRF.Harnack
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {ι : Type*} [Fintype ι]

def reaction (e : ι → V) (A B C : Form V) : ℝ :=
  2 * contract e B A - 2 * contract e C C.flip

def difference (e : ι → V) (A B C : Form V) : ℝ :=
  contract e A B - contract e C C.flip

def paired (J : V →ₗ[ℝ] V) (A : Form V) : Form V := A + twist J A
def mixed (J : V →ₗ[ℝ] V) (C : Form V) : Form V := C - twist J C

theorem difference_nonneg (e : ι → V) (A B C : Form V)
    (a : ∀ u v, A u v = A v u) (b : ∀ u v, B u v = B v u)
    (q : ∀ u v, 0 ≤ A u u + B v v + 2 * C u v) :
    0 ≤ difference e A B C := by
  have t := block_trace A B C a b q e
  simp only [Finset.sum_sub_distrib] at t
  exact t

variable {e : ι → V} {J : V →ₗ[ℝ] V}

theorem paired_contract (h : SkewFrame e J) (j : ∀ x, J (J x) = -x)
    (B A : Form V) :
    contract e (paired J B) (paired J A) =
      2 * contract e B A + 2 * contract e (twist J B) A := by
  unfold paired
  rw [contract_add_left,contract_add_right,contract_add_right,
    h.both B (twist J A), twist_twice j, h.both B A]
  ring

theorem mixed_contract (h : SkewFrame e J) (j : ∀ x, J (J x) = -x)
    (C : Form V) :
    contract e (mixed J C) (mixed J C).flip =
      2 * contract e C C.flip + 2 * contract e (-leftJ J C) (-leftJ J C).flip := by
  have neg : contract e (-leftJ J C) (-leftJ J C).flip =
      contract e (leftJ J C) (leftJ J C).flip := by
    simp [contract,LinearMap.flip_apply]
  have eq : (mixed J C).flip = C.flip - twist J C.flip := rfl
  rw [neg, h.cross, eq]
  unfold mixed
  rw [contract_sub_left,contract_sub_right,contract_sub_right,
    h.both C (twist J C.flip),twist_twice j,h.both C C.flip]
  ring

theorem pair_reaction (h : SkewFrame e J) (j : ∀ x, J (J x) = -x)
    (A B C : Form V) :
    reaction e A B C + reaction e A (twist J B) (-leftJ J C) =
      difference e (paired J B) (paired J A) (mixed J C) := by
  unfold reaction difference
  rw [paired_contract h j,mixed_contract h j]
  ring

end AncientKRF.Harnack
