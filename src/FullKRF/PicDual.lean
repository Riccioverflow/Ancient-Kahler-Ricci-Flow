import FullKRF.PicTrace

/-! # Conjugation by the skew pairing on the two sets of directions -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

variable {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}

def twist (v : ι ⊕ ι → ℂ) : ι ⊕ ι → ℂ :=
  Sum.elim (fun i => conj (v (.inr i))) (fun i => -conj (v (.inl i)))

omit [Fintype ι] in
@[simp] theorem twist_left (v : ι ⊕ ι → ℂ) (i : ι) :
    twist v (.inl i) = conj (v (.inr i)) := rfl
omit [Fintype ι] in
@[simp] theorem twist_right (v : ι ⊕ ι → ℂ) (i : ι) :
    twist v (.inr i) = -conj (v (.inl i)) := rfl

omit [Fintype ι] in
theorem twist_twice (v : ι ⊕ ι → ℂ) : twist (twist v) = -v := by
  funext i
  cases i <;> simp

theorem twist_pair (v w : ι ⊕ ι → ℂ) :
    star (twist v) ⬝ᵥ twist w = conj (star v ⬝ᵥ w) := by
  simp [dotProduct,Fintype.sum_sum_type,add_comm]

def dual (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks (of fun i j => conj (A (.inr i) (.inr j)))
    (of fun i j => -conj (A (.inr i) (.inl j)))
    (of fun i j => -conj (A (.inl i) (.inr j)))
    (of fun i j => conj (A (.inl i) (.inl j)))

omit [Fintype ι] in
theorem dual_hermitian (ha : A.IsHermitian) : (dual A).IsHermitian := by
  have h (i j) : conj (A j i) = A i j := ha.apply i j
  unfold Matrix.IsHermitian
  ext i j
  cases i <;> cases j <;> simp [dual,h]

theorem dual_mul (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (v : ι ⊕ ι → ℂ) :
    dual A *ᵥ v = -twist (A *ᵥ twist v) := by
  funext i
  cases i <;>
    simp [mulVec,dotProduct,Fintype.sum_sum_type,dual,Finset.sum_neg_distrib]; ring

theorem dual_quad (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (v : ι ⊕ ι → ℂ) :
    star v ⬝ᵥ (dual A *ᵥ v) = conj (star (twist v) ⬝ᵥ (A *ᵥ twist v)) := by
  rw [dual_mul,← twist_pair,twist_twice,star_neg,neg_dotProduct,dotProduct_neg]

theorem dual_trace_nonneg (ha : A.IsHermitian)
    (hp : ∀ v, 0 ≤ star (twist (A *ᵥ v)) ⬝ᵥ (A *ᵥ twist (A *ᵥ v))) :
    0 ≤ (A * dual A).trace := by
  apply trace_nonneg_on_ranges ha (dual_hermitian ha)
  · intro v
    rw [dual_quad]
    exact star_nonneg_iff.mpr (hp v)
  · intro v
    rw [dual_mul,star_neg,mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]
    exact hp (twist v)


/-- The mixed part of Hamilton's curvature reaction. -/
def sharp (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : ℝ :=
  ∑ i, ∑ j, (A (.inl i) (.inl j) * A (.inr i) (.inr j) -
    A (.inl i) (.inr j) * A (.inr i) (.inl j)).re

theorem sharp_nonneg (ha : A.IsHermitian)
    (hp : ∀ v, 0 ≤ star (twist (A *ᵥ v)) ⬝ᵥ (A *ᵥ twist (A *ᵥ v))) :
    0 ≤ sharp A := by
  have hs := (Complex.nonneg_iff.mp (dual_trace_nonneg ha hp)).1
  have h (i j) : conj (A j i) = A i j := ha.apply i j
  suffices hh : (A * dual A).trace.re = 2 * sharp A by linarith
  simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_sum_type,dual,fromBlocks_apply₁₁,
    fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,of_apply,h,
    sharp,Complex.add_re,Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re,Complex.sub_re,Complex.neg_re,Complex.neg_im]
  ring

end AncientKRF.Paper.Isotropic
end
