import FullKRF.PicPenalty

/-! # The diagonal correction to the mixed Gram matrix and its exact trace cost -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι]

def adjusted (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (δ : ℝ) :=
  A + (δ:ℂ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)

omit [Fintype ι] in
theorem adjusted_hermitian {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}
    (ha : A.IsHermitian) (δ : ℝ) : (adjusted A δ).IsHermitian := by
  unfold IsHermitian adjusted
  rw [conjTranspose_add,ha.eq,conjTranspose_smul,conjTranspose_one,Complex.star_def,
    Complex.conj_ofReal]

theorem adjusted_eval (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (δ : ℝ) (a b : Vec ι) :
    let v := Sum.elim b (-a)
    (star v ⬝ᵥ (adjusted A δ *ᵥ v)).re = (star v ⬝ᵥ (A *ᵥ v)).re + δ * (mass a + mass b) := by
  intro v
  have h : mass v = mass a + mass b := by
    simp [mass_sum,v,Fintype.sum_sum_type,add_comm]
  rw [adjusted,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul,← h]
  rfl

theorem Form.LowerTest.adjusted_positive {R : Form ι} {z w : Vec ι} {δ : ℝ}
    (h : R.LowerTest z w δ) : (adjusted (R.gram z w) δ).PosSemidef := by
  have ha := adjusted_hermitian (R.hermitian z w) δ
  apply PosSemidef.of_dotProduct_mulVec_nonneg ha
  intro v
  apply Complex.nonneg_iff.mpr
  constructor
  · let a := -Form.right v
    let b := Form.left v
    have hv : v = Sum.elim b (-a) := by
      funext i
      cases i <;> simp [a,b,Form.left,Form.right]
    rw [hv,adjusted_eval,R.mixed_gram]
    exact h.mixed_bound a b
  apply Eq.symm
  apply Complex.conj_eq_iff_im.mp
  let A := adjusted (R.gram z w) δ
  change star (star v ⬝ᵥ (A *ᵥ v)) = _
  rw [← star_dotProduct (A *ᵥ v) v,star_mulVec,ha.eq,← dotProduct_mulVec]

theorem adjusted_sharp (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (δ : ℝ) :
    sharp (adjusted A δ) = sharp A + δ * (A.trace.re + Fintype.card ι * δ) := by
  have hs : δ * (A.trace.re + Fintype.card ι * δ) =
      ∑ i : ι, ∑ j : ι, if i = j then
        δ * ((A (.inl i) (.inl i)).re + (A (.inr i) (.inr i)).re + δ) else 0 := by
    simp [Matrix.trace,diag_apply,Fintype.sum_sum_type,Complex.re_sum,← Finset.mul_sum,
      Finset.sum_add_distrib]
  rw [hs]
  simp only [sharp,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · subst j
    simp [adjusted,Complex.mul_re]
    ring
  simp [adjusted,he]



theorem Form.LowerTest.reaction_bound {R : Form ι} {z w : Vec ι} {δ : ℝ}
    (h : R.LowerTest z w δ) :
    -2 * δ * ((R.gram z w).trace.re + Fintype.card ι * δ) ≤ R.reaction z w := by
  have ha := h.adjusted_positive
  have hs := sharp_nonneg ha.isHermitian (fun v => ha.dotProduct_mulVec_nonneg _)
  rw [adjusted_sharp] at hs
  have hq : 0 ≤ R.square z w := by unfold square; positivity
  unfold Form.reaction
  linarith only [hs,hq]

end AncientKRF.Paper.Isotropic
end
