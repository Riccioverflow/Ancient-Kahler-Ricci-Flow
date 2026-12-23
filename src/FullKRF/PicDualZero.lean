import FullKRF.PicDual
import Mathlib.Analysis.Matrix.Order

/-! # Trace equality forces the symplectic pairing to vanish on the image -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

open scoped MatrixOrder
theorem mul_zero_of_trace {A B : Matrix ι ι ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (ht : (A * B).trace = 0) : A * B = 0 := by
  classical
  obtain ⟨S,hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  obtain ⟨T,ht'⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  rw [star_eq_conjTranspose] at hs ht'
  have hh : S * Tᴴ = 0 := by
    apply trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,trace_mul_cycle,
      ← ht,hs,ht']
    simp only [Matrix.mul_assoc]
  rw [hs,ht',Matrix.mul_assoc,← Matrix.mul_assoc S,hh,Matrix.zero_mul,Matrix.mul_zero]

variable {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}

theorem dual_disjoint (ha : A.PosSemidef) (hs : sharp A = 0) :
    A * dual A = 0 := by
  have hb : (dual A).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg (dual_hermitian ha.isHermitian)
    intro v
    rw [dual_quad]
    exact star_nonneg_iff.mpr (ha.dotProduct_mulVec_nonneg _)
  have h (i j) : conj (A j i) = A i j := ha.isHermitian.apply i j
  have hr : (A * dual A).trace.re = 2 * sharp A := by
    simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_sum_type,dual,fromBlocks_apply₁₁,
      fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,of_apply,h,
      sharp,Complex.add_re,Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re,Complex.sub_re,Complex.neg_re,Complex.neg_im]
    ring
  apply mul_zero_of_trace ha hb
  have hi : 0 ≤ (A * dual A).trace :=
    dual_trace_nonneg ha.isHermitian fun _ => ha.dotProduct_mulVec_nonneg _
  apply Complex.ext
  · rw [hr,hs,mul_zero,Complex.zero_re]
  exact (Complex.nonneg_iff.mp hi).2.symm

theorem twist_vanish (ha : A.PosSemidef) (hs : sharp A = 0) (v : ι ⊕ ι → ℂ) :
    A *ᵥ twist (A *ᵥ v) = 0 := by
  have hh : dual A *ᵥ twist v = twist (A *ᵥ v) := by
    rw [dual_mul,twist_twice,mulVec_neg]
    funext i
    cases i <;> simp
  rw [← hh,mulVec_mulVec,dual_disjoint ha hs,Matrix.zero_mulVec]

end AncientKRF.Paper.Isotropic
end
