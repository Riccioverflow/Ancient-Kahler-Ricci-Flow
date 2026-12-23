import FullKRF.PicTrace

/-! # Complex curvature forms in a real orthonormal basis -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

abbrev Vec (ι : Type*) := ι → ℂ

structure Form (ι : Type*) where
  eval : Vec ι → Vec ι → Vec ι → Vec ι → ℂ
  add₁ : ∀ a a' b c d, eval (a+a') b c d = eval a b c d + eval a' b c d
  smul₁ : ∀ (r : ℂ) a b c d, eval (r • a) b c d = r * eval a b c d
  skew : ∀ a b c d, eval a b c d = -eval b a c d
  swap : ∀ a b c d, eval a b c d = eval c d a b
  real : ∀ a b c d, conj (eval a b c d) = eval (star a) (star b) (star c) (star d)

namespace Form
variable (R : Form ι)
omit [Fintype ι]

theorem skew' (a b c d) : R.eval a b c d = -R.eval a b d c := by
  rw [R.swap,R.skew c d,R.swap d c]

theorem add₂ (a b b' c d) :
    R.eval a (b+b') c d = R.eval a b c d + R.eval a b' c d := by
  rw [R.skew,R.add₁,R.skew b a,R.skew b' a]; ring

theorem add₃ (a b c c' d) :
    R.eval a b (c+c') d = R.eval a b c d + R.eval a b c' d := by
  rw [R.swap,R.add₁,R.swap c d,R.swap c' d]

theorem add₄ (a b c d d') :
    R.eval a b c (d+d') = R.eval a b c d + R.eval a b c d' := by
  rw [R.swap,R.add₂,R.swap c d,R.swap c d']

theorem smul₂ (r : ℂ) (a b c d) :
    R.eval a (r • b) c d = r * R.eval a b c d := by
  rw [R.skew,R.smul₁,R.skew b a]; ring

theorem smul₃ (r : ℂ) (a b c d) :
    R.eval a b (r • c) d = r * R.eval a b c d := by
  rw [R.swap,R.smul₁,R.swap c d]

theorem smul₄ (r : ℂ) (a b c d) :
    R.eval a b c (r • d) = r * R.eval a b c d := by
  rw [R.swap,R.smul₂,R.swap c d]

theorem diag₁ (a c d) : R.eval a a c d = 0 := by
  linear_combination (R.skew a a c d) / 2

theorem diag₂ (a b c) : R.eval a b c c = 0 := by
  rw [R.swap,R.diag₁]

theorem neg₂ (a b c d) : R.eval a (-b) c d = -R.eval a b c d := by
  simpa using R.smul₂ (-1) a b c d

theorem neg₄ (a b c d) : R.eval a b c (-d) = -R.eval a b c d := by
  simpa using R.smul₄ (-1) a b c d

def sec (z w : Vec ι) := (R.eval (star z) (star w) z w).re

theorem sec_cast (z w : Vec ι) : (R.sec z w : ℂ) = R.eval (star z) (star w) z w := by
  apply Complex.conj_eq_iff_re.mp
  rw [R.real,star_star,star_star,R.swap]

theorem sec_swap (z w : Vec ι) : R.sec z w = R.sec w z := by
  unfold sec
  rw [R.skew,R.skew' (star w),neg_neg]

theorem sec_shear (z w : Vec ι) (r : ℂ) : R.sec z (w+r • z) = R.sec z w := by
  unfold sec
  simp only [star_add,star_smul,R.add₂,R.add₄,R.smul₂,R.smul₄,R.diag₁,R.diag₂,
    mul_zero,add_zero]

end Form

end AncientKRF.Paper.Isotropic
end
