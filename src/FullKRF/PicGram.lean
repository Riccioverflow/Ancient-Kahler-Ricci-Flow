import FullKRF.PicForm
import FullKRF.PicDual

/-! # Matrix of curvature on variations of a decomposable complex bivector -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι]
def unit (i : ι) : Vec ι := Pi.single i 1

omit [Fintype ι] in
@[simp] theorem unit_real (i : ι) : star (unit i) = unit i := by
  funext j
  simp [unit, Pi.single_apply]

theorem sum_unit (v : Vec ι) : ∑ i, v i • unit i = v := by
  funext j
  simp [unit,Finset.sum_apply,Pi.single_apply]

theorem dot_linear (f : Vec ι →ₗ[ℂ] ℂ) (v : Vec ι) :
    (∑ i, v i * f (unit i)) = f v := by
  simpa using congrArg f (sum_unit v)

namespace Form
variable (R : Form ι)

def gram (z w : Vec ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks
    (of fun i j => R.eval (star z) (unit i) z (unit j))
    (of fun i j => R.eval (star z) (unit i) w (unit j))
    (of fun i j => R.eval (star w) (unit i) z (unit j))
    (of fun i j => R.eval (star w) (unit i) w (unit j))

omit [Fintype ι] in
theorem hermitian (z w : Vec ι) : (R.gram z w).IsHermitian := by
  unfold IsHermitian
  ext i j
  cases i <;> cases j <;>
    simp only [conjTranspose_apply,gram,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,of_apply,Complex.star_def,R.real,
      unit_real,star_star] <;> apply R.swap

theorem row₂ (a b c d : Vec ι) :
    (∑ i, b i * R.eval a (unit i) c d) = R.eval a b c d :=
  dot_linear ⟨⟨fun v => R.eval a v c d,fun _ _ => R.add₂ ..⟩,fun _ _ => R.smul₂ ..⟩ b

theorem row₄ (a b c d : Vec ι) :
    (∑ i, R.eval a b c (unit i) * d i) = R.eval a b c d := by
  simp_rw [mul_comm _ (d _)]
  exact dot_linear ⟨⟨fun v => R.eval a b c v,fun _ _ => R.add₄ ..⟩,fun _ _ => R.smul₄ ..⟩ d

abbrev left (v : ι ⊕ ι → ℂ) := fun i => v (.inl i)
abbrev right (v : ι ⊕ ι → ℂ) := fun i => v (.inr i)

theorem gram_left (z w b : Vec ι) (v : ι ⊕ ι → ℂ) :
    b ⬝ᵥ left (R.gram z w *ᵥ v) =
      R.eval (star z) b z (left v) + R.eval (star z) b w (right v) := by
  simp only [left,dotProduct,mulVec,gram,Fintype.sum_sum_type,
    fromBlocks_apply₁₁,fromBlocks_apply₁₂,of_apply]
  simp_rw [R.row₄ (d := left v),R.row₄ (d := right v),mul_add]
  rw [Finset.sum_add_distrib,R.row₂,R.row₂]

theorem gram_right (z w b : Vec ι) (v : ι ⊕ ι → ℂ) :
    b ⬝ᵥ right (R.gram z w *ᵥ v) =
      R.eval (star w) b z (left v) + R.eval (star w) b w (right v) := by
  simp only [right,dotProduct,mulVec,gram,Fintype.sum_sum_type,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,of_apply]
  simp_rw [R.row₄ (d := left v),R.row₄ (d := right v),mul_add]
  rw [Finset.sum_add_distrib,R.row₂,R.row₂]


/-- The Hermitian square of the first variation a ∧ w + z ∧ b. -/
def mixed (z w a b : Vec ι) : ℂ :=
  R.eval (star a) (star w) a w + R.eval (star a) (star w) z b +
  R.eval (star z) (star b) a w + R.eval (star z) (star b) z b

theorem mixed_gram (z w a b : Vec ι) :
    let v := Sum.elim b (-a)
    star v ⬝ᵥ (R.gram z w *ᵥ v) = R.mixed z w a b := by
  intro v
  have he : star v ⬝ᵥ (R.gram z w *ᵥ v) =
      star b ⬝ᵥ left (R.gram z w *ᵥ v) + star (-a) ⬝ᵥ right (R.gram z w *ᵥ v) := by
    rw [dotProduct,Fintype.sum_sum_type]
    rfl
  rw [he,R.gram_left,R.gram_right]
  have el : left v = b := rfl
  have er : right v = -a := rfl
  rw [el,er,star_neg,mixed]
  simp only [R.neg₂,R.neg₄,R.skew' _ _ w a,R.skew (star w) (star a)]
  ring

theorem image_constraints (z w : Vec ι) (v : ι ⊕ ι → ℂ) :
    let a := star (left (R.gram z w *ᵥ v))
    let b := star (right (R.gram z w *ᵥ v))
    z ⬝ᵥ a = 0 ∧ w ⬝ᵥ b = 0 ∧ z ⬝ᵥ b + w ⬝ᵥ a = 0 := by
  dsimp only
  rw [dotProduct_star,dotProduct_comm _ (star z),R.gram_left,
    dotProduct_star w (right _),dotProduct_comm _ (star w),R.gram_right,
    dotProduct_star z (right _),dotProduct_comm _ (star z),R.gram_right,
    dotProduct_star w (left _),dotProduct_comm _ (star w),R.gram_left]
  simp only [R.diag₁,R.skew (star w) (star z),star_add,star_neg,star_zero]
  exact ⟨by ring,by ring,by ring⟩

theorem sharp_of_mixed (z w : Vec ι)
    (hp : ∀ a b, z ⬝ᵥ a = 0 → w ⬝ᵥ b = 0 → z ⬝ᵥ b + w ⬝ᵥ a = 0 →
      0 ≤ (R.mixed z w a b).re) :
    0 ≤ sharp (R.gram z w) := by
  apply sharp_nonneg (R.hermitian z w)
  intro v
  let u := R.gram z w *ᵥ v
  let a := star (left u)
  let b := star (right u)
  obtain ⟨ha,hb,hc⟩ := R.image_constraints z w v
  have he : twist (R.gram z w *ᵥ v) = Sum.elim b (-a) := rfl
  have hh := R.mixed_gram z w a b
  rw [he,hh]
  apply Complex.nonneg_iff.mpr
  refine ⟨hp a b ha hb hc,?_⟩
  apply Eq.symm
  apply Complex.conj_eq_iff_im.mp
  rw [mixed,map_add,map_add,map_add,R.real,R.real,R.real,R.real,star_star a,star_star w,star_star z,star_star b,
    R.swap a w (star a),R.swap a w (star z),R.swap z b (star a),R.swap z b (star z)]
  ring

end Form

end AncientKRF.Paper.Isotropic
end
