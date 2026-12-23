import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A trace comparison for the two variations of a matrix Harnack quantity

Both families of vectors can be redundant. The inequality is used for
the two choices of signs in the complex variation of a null pair.
-/
noncomputable section
open Matrix
open scoped BigOperators
namespace AncientKRF.Harnack

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {ι : Type*} [Fintype ι]

theorem gram_nonneg (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (s : ∀ x y, B x y = B y x) (h : ∀ x, 0 ≤ B x x) (u : ι → V) :
    (Matrix.of fun i j => B (u i) (u j)).PosSemidef := by
  classical
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simpa using s (u j) (u i)
  · intro f
    have a := h (∑ i, f i • u i)
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum] at a
    rw [Finset.sum_comm] at a
    simpa only [dotProduct, star_trivial, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum,
      mul_assoc,mul_left_comm,mul_comm] using a

theorem contraction_nonneg (A B : Matrix ι ι ℝ)
    (a : A.PosSemidef) (b : B.PosSemidef) : 0 ≤ ∑ i, ∑ j, A i j * B i j := by
  classical
  obtain ⟨n,w,rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp a
  simp only [Matrix.sum_apply,Finset.sum_mul,vecMulVec_apply,star_trivial]
  simp_rw [show ∀ i, (∑ j, ∑ k, w k i * w k j * B i j) =
      ∑ k, ∑ j, w k i * w k j * B i j from fun i => Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro k _
  have e := b.dotProduct_mulVec_nonneg (w k)
  simpa only [dotProduct,star_trivial,Matrix.mulVec,Finset.mul_sum,
    mul_assoc,mul_left_comm,mul_comm] using e

theorem cross_trace (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (s : ∀ x y, B x y = B y x) (h : ∀ x, 0 ≤ B x x) (u v : ι → V) :
    0 ≤ ∑ i, ∑ j, (B (u i) (u j) * B (v i) (v j) - B (u i) (v j) * B (u j) (v i)) := by
  let p : ι ⊕ ι → V := Sum.elim u v
  let q : ι ⊕ ι → V := Sum.elim v (fun i => -u i)
  have e := contraction_nonneg _ _ (gram_nonneg B s h p) (gram_nonneg B s h q)
  simp only [Matrix.of_apply,Fintype.sum_sum_type,p,q,Sum.elim_inl,Sum.elim_inr,map_neg,
    LinearMap.neg_apply,neg_neg] at e
  have w (i j : ι) : B (v i) (u j) = B (u j) (v i) := s _ _
  simp_rw [w] at e
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    mul_neg, mul_comm] at e ⊢
  linarith

end AncientKRF.Harnack
