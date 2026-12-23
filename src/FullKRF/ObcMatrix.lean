import KRFRank.BlockPairTrace

/-! # Trace inequality with a general mixed block
The normal directions of the Hermitian orthogonality constraint contribute
mixed blocks that need not be symmetric. Adapted from KRFRank.BlockPairTrace.
-/
noncomputable section
namespace AncientKRF.Paper.Orthogonal
open Matrix
set_option maxHeartbeats 1300000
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


structure Blocks (ι : Type*) where
  A : ι → ι → ℝ
  B : ι → ι → ℝ
  C : ι → ι → ℝ

namespace Blocks
variable (P : Blocks ι)

def eval (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (P.A i j * (x i*x j) + P.B i j * (y i*y j) +
    P.C i j * (x i*y j) + P.C j i * (y i*x j))

def pairing : ℝ :=
  ∑ i, ∑ j, (P.A i j * P.B i j - P.C i j * P.C j i)

def symmetric : Prop := (∀ i j, P.A i j = P.A j i) ∧ (∀ i j, P.B i j = P.B j i)

def matrix := fromBlocks (Matrix.of P.A) (Matrix.of P.C)
  (Matrix.of (fun i j => P.C j i)) (Matrix.of P.B)

theorem split (x : ι ⊕ ι → ℝ) :
    (∑ i, ∑ j, x i * (P.matrix i j * x j)) =
      P.eval (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  simp only [matrix,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂,of_apply,eval,Function.comp_apply]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem positive (hs : P.symmetric) (hp : ∀ x y, 0 ≤ P.eval x y) :
    0 ≤ P.pairing := by
  obtain ⟨ha,hb⟩ := hs
  have hm : P.matrix.PosSemidef := by
    apply posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · unfold Matrix.IsHermitian
      ext i j
      cases i <;> cases j <;> simp [matrix,ha,hb]
    intro x
    simp only [dotProduct,mulVec,Pi.star_apply,star_trivial,Finset.mul_sum,split]
    exact hp _ _
  let D : Blocks ι := ⟨P.B,P.A,fun i j => -P.C j i⟩
  have ht := dual_sum hm D.matrix (fun x => by
    rw [split]
    refine (hp (x ∘ Sum.inr) (-(x ∘ Sum.inl))).trans_eq ?_
    unfold eval
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp only [D,Pi.neg_apply]; ring)
  simp only [matrix,D,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂,of_apply,← Finset.sum_add_distrib] at ht
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 2 by norm_num)
  refine ht.trans_eq ?_
  simp only [pairing,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Blocks
end AncientKRF.Paper.Orthogonal
end
