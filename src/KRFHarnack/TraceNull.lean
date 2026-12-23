import KRFHarnack.Hessian
import Mathlib.Algebra.QuadraticDiscriminant

/-! # From a scalar contact to all paired contacts. -/
noncomputable section
namespace AncientKRF.Harnack

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]

theorem form_trace_zero (A : Form V) (symm : ∀ a b, A a b = A b a)
    (e : Module.Basis ι ℝ V) (pos : ∀ a, 0 ≤ A a a)
    (z : ∑ i, A (e i) (e i) = 0) (w : V) : A w w = 0 := by
  have d := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pos (e i))).mp z
  have n (i : ι) : A (e i) w = 0 := by
    have hp (r : ℝ) : 0 ≤ A (e i) (e i) * (r*r) + 2 * A (e i) w * r + A w w := by
      have b := pos (r • e i + w)
      simp only [map_add,map_smul,LinearMap.smul_apply,LinearMap.add_apply,
        smul_eq_mul,symm w (e i)] at b
      linarith only [b]
    have hd := discrim_le_zero hp
    rw [discrim,d i (Finset.mem_univ i)] at hd
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [hd]) (sq_nonneg _))
  calc
    A w w = A (∑ i, (e.repr w) i • e i) w := by rw [e.sum_repr]
    _ = 0 := by simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,n,mul_zero,Finset.sum_const_zero]

namespace Data

theorem pair_shiftM (D : Data V) (J : V →ₗ[ℝ] V) (w v : V) :
    D.pair J w v = paired J (D.shiftM v) w w := by
  change D.test w v + D.test (J w) v = D.shiftM v w w + D.shiftM v (J w) (J w)
  rw [shiftM_apply,shiftM_apply,test,test]
  ring

theorem all_null (D : Data V) (J : V →ₗ[ℝ] V) (v : V)
    (e : Module.Basis ι ℝ V) (pos : ∀ w, 0 ≤ D.pair J w v)
    (z : ∑ i, D.pair J (e i) v = 0) (w : V) : D.pair J w v = 0 := by
  simp only [pair_shiftM] at pos z ⊢
  exact form_trace_zero _ (paired_symm _ (D.shift v).symm) e pos z w

end Data
end AncientKRF.Harnack
