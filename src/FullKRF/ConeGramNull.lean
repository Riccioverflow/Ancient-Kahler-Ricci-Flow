import FullKRF.ConeReaction

/-! # The complete Hermitian form of vertical variations is semidefinite at a zero -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Form
variable {R : Form ι} {z w : Vec ι} [DecidableEq ι]

theorem gram_positive (h : R.PositiveCone) (hz : R.sec z w = 0) :
    (R.gram z w).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg (R.hermitian z w)
  intro v
  apply Complex.nonneg_iff.mpr
  constructor
  · let a := -right v
    let b := left v
    have hv : v = Sum.elim b (-a) := by
      funext i
      cases i <;> simp [a,b,left,right]
    rw [hv,R.mixed_gram]
    exact mixed_at_zero h hz a b
  apply Eq.symm
  apply Complex.conj_eq_iff_im.mp
  change star (star v ⬝ᵥ (R.gram z w *ᵥ v)) = _
  rw [← star_dotProduct (R.gram z w *ᵥ v) v,star_mulVec,(R.hermitian z w).eq,← dotProduct_mulVec]

theorem sharp_zero (h : R.PositiveCone) (hz : R.sec z w = 0) (hq : R.reaction z w ≤ 0) :
    sharp (R.gram z w) = 0 := by
  have hs := R.sharp_of_mixed z w (fun a b _ _ _ => mixed_at_zero h hz a b)
  have hh : 0 ≤ R.square z w := by unfold square; positivity
  unfold reaction at hq
  linarith only [hs,hh,hq]

end Form

end AncientKRF.Paper.Isotropic
end
