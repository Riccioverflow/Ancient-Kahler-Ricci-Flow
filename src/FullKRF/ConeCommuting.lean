import FullKRF.ConeGramNull
import FullKRF.PicDualRank
import FullKRF.ConeCross

/-! # Equality in the Hamilton reaction on real and complex null planes -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Form
variable {R : Form ι} {z w : Vec ι} [DecidableEq ι]

theorem gram_dual_zero (h : R.PositiveCone) (hz : R.sec z w = 0) (hq : R.reaction z w ≤ 0) :
    R.gram z w * dual (R.gram z w) = 0 :=
  dual_disjoint (gram_positive h hz) (sharp_zero h hz hq)

theorem gram_rank (h : R.PositiveCone) (hz : R.sec z w = 0) (hq : R.reaction z w ≤ 0) :
    (R.gram z w).rank ≤ Fintype.card ι :=
  half_rank (gram_positive h hz) (sharp_zero h hz hq)

def jac (R : Form ι) (z w : Vec ι) : Matrix ι ι ℂ :=
  of fun i j => R.eval z (unit i) w (unit j)

omit [Fintype ι] in
theorem jac_real (hz : star z = z) (hw : star w = w) (i j : ι) :
    conj (R.eval z (unit i) w (unit j)) = R.eval z (unit i) w (unit j) := by
  rw [R.real,hz,hw,unit_real,unit_real]

theorem jac_symm (h : R.PositiveCone) (hB : Pinching.Bianchi R)
    (hz : star z = z) (hw : star w = w) (he : R.sec z w = 0) (hq : R.reaction z w ≤ 0) :
    R.jac z w = R.jac w z := by
  ext i j
  have ht := null_row h he hq (unit j) (unit i)
  rw [hz,hw] at ht
  have hh := hB z (unit i) w (unit j)
  rw [ht,add_zero,sub_eq_zero,R.swap z (unit j)] at hh
  exact hh

theorem jac_relations (h : R.PositiveCone) (hB : Pinching.Bianchi R)
    (hz : star z = z) (hw : star w = w) (he : R.sec z w = 0) (hq : R.reaction z w ≤ 0) :
    let A := R.jac z z
    let B := R.jac z w
    let C := R.jac w w
    A*C = B*B ∧ A*B = B*A ∧ B*C = C*B ∧ C*A = B*B := by
  have hb := jac_symm h hB hz hw he hq
  let A := R.jac z z
  let B := R.jac z w
  let C := R.jac w w
  have hu : R.gram z w = fromBlocks A B B C := by
    change fromBlocks (R.jac (star z) z) (R.jac (star z) w) (R.jac (star w) z)
      (R.jac (star w) w) = _
    rw [hz,hw,← hb]
  have hv : dual (R.gram z w) = fromBlocks C (-B) (-B) A := by
    rw [hu]
    ext i j
    cases i <;> cases j <;>
      simp only [dual,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
        of_apply,A,B,C,jac,jac_real hz hz,jac_real hz hw,jac_real hw hw] <;> rfl
  have ht := gram_dual_zero h he hq
  rw [hv,hu,fromBlocks_multiply] at ht
  have h₁ := congrArg Matrix.toBlocks₁₁ ht
  have h₂ := congrArg Matrix.toBlocks₁₂ ht
  have h₃ := congrArg Matrix.toBlocks₂₁ ht
  have h₄ := congrArg Matrix.toBlocks₂₂ ht
  simp only [toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₁₂,toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂,Matrix.mul_neg] at h₁ h₂ h₃ h₄
  change A * C + -(B * B) = 0 at h₁
  change -(A * B) + B * A = 0 at h₂
  change B * C + -(C * B) = 0 at h₃
  change -(B * B) + C * A = 0 at h₄
  exact ⟨sub_eq_zero.mp h₁,neg_add_eq_zero.mp h₂,sub_eq_zero.mp h₃,(neg_add_eq_zero.mp h₄).symm⟩

end Form

end AncientKRF.Paper.Isotropic
end
