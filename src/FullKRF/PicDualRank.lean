import FullKRF.PicDualZero
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Half-dimensional rank bound for the image of the variation form -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

variable {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}

theorem dual_rank (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : A.rank ≤ (dual A).rank := by
  classical
  let e := Equiv.sumComm ι ι
  let S := diagonal (Sum.elim (fun _ : ι => (1:ℂ)) (fun _ : ι => (-1:ℂ)))
  let B := (dual A)ᴴᵀ.submatrix e e
  have hh : A = S * B * S := by
    ext i j
    cases i <;> cases j <;> simp [S,B,e,mul_diagonal,diagonal_mul,dual]
  calc
    A.rank = (S * B * S).rank := congrArg Matrix.rank hh
    _ ≤ B.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    _ = (dual A).rank := by
      unfold B
      rw [rank_submatrix,rank_transpose,rank_conjTranspose]

theorem half_rank (ha : A.PosSemidef) (hs : sharp A = 0) : A.rank ≤ Fintype.card ι := by
  have ht := rank_add_rank_le_card_of_mul_eq_zero (dual_disjoint ha hs)
  rw [Fintype.card_sum] at ht
  have he := dual_rank A
  omega

end AncientKRF.Paper.Isotropic
end
