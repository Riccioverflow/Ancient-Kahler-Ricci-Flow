import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith

/-! # A trace inequality for a positive block form with symmetric off-diagonal block -/
noncomputable section
namespace AncientKRF.KahlerIdentities
open Matrix
set_option maxHeartbeats 950000

variable {ι : Type*} [Fintype ι]


private theorem dual_sum {A : Matrix ι ι ℝ} (ha : A.PosSemidef) (B : Matrix ι ι ℝ)
    (hb : ∀ x : ι → ℝ, 0 ≤ ∑ i, ∑ j, x i * (B i j * x j)) :
    0 ≤ ∑ i, ∑ j, B i j * A i j := by
  obtain ⟨n,v,rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp ha
  simp only [Matrix.sum_apply,vecMulVec_apply,star_trivial,Finset.mul_sum]
  conv_rhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun k _ => ?_
  refine (hb (v k)).trans_eq ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def blockValue (A B C : ι → ι → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j * (x i * x j) + B i j * (y i * y j) +
    C i j * (x i * y j + y i * x j))

private theorem split_sum (A B C : ι → ι → ℝ) (x : ι ⊕ ι → ℝ) :
    (∑ i, ∑ j, x i * (fromBlocks (Matrix.of A) (Matrix.of C) (Matrix.of C)
      (Matrix.of B) i j * x j)) =
    blockValue A B C (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  simp only [Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂,of_apply,blockValue,Function.comp_apply]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem block_trace {A B C : ι → ι → ℝ}
    (ha : ∀ i j, A i j = A j i) (hb : ∀ i j, B i j = B j i)
    (hc : ∀ i j, C i j = C j i) (hp : ∀ x y, 0 ≤ blockValue A B C x y) :
    0 ≤ ∑ i, ∑ j, (A i j * B i j - (C i j)^2) := by
  let M := fromBlocks (Matrix.of A) (Matrix.of C) (Matrix.of C) (Matrix.of B)
  have hm : M.PosSemidef := by
    apply posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · unfold Matrix.IsHermitian
      ext i j
      cases i <;> cases j <;> simp [M,ha,hb,hc]
    intro x
    simp only [M,dotProduct,mulVec,Pi.star_apply,star_trivial,Finset.mul_sum,split_sum]
    exact hp _ _
  have ht := dual_sum hm (fromBlocks (Matrix.of B) (Matrix.of (-C)) (Matrix.of (-C))
      (Matrix.of A)) (fun x => by
    rw [split_sum]
    refine (hp (x ∘ Sum.inr) (-(x ∘ Sum.inl))).trans_eq ?_
    unfold blockValue
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp only [Pi.neg_apply]; ring)
  simp only [M,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂,of_apply,Pi.neg_apply,← Finset.sum_add_distrib] at ht
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 2 by norm_num)
  refine ht.trans_eq ?_
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end AncientKRF.KahlerIdentities
end
