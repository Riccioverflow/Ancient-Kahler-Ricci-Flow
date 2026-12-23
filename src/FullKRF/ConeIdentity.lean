import FullKRF.ConeShift
import FullKRF.ConeCross

/-! # Exact reaction identity for the deformed curvature cone -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Pinching
variable [DecidableEq ι] (R : Form ι) (l : ι → ℝ) (s : ℝ)

def deformed := difference R (product (correction l s))

def rate (a b c d : Vec ι) :=
  q R a b c d - 2 * s * kn (weighted R l) dotProduct a b c d +
    (s:ℂ)^2 * tr (l^2) * kn dotProduct dotProduct a b c d

set_option maxHeartbeats 4000000 in
theorem identity (hb : Bianchi R) (he : ric R = diag l) (a b c d : Vec ι) :
    rate R l s a b c d = q (deformed R l s) a b c d +
      (s:ℂ) * (2 - (Fintype.card ι - 2 : ℂ) * s) *
        kn (diag (excess l s)) (diag (excess l s)) a b c d +
      2 * (s:ℂ)^2 * kn (diag (l^2)) dotProduct a b c d -
      (s:ℂ)^4 * (tr l:ℂ)^2 * kn dotProduct dotProduct a b c d := by
  rw [rate,deformed,subtract_q,cross_product _ hb,q_product]
  simp only [kn,ric_product,weighted_product,weighted_correction l s R,he,tr_correction,
    tr_correction_sq,diag_correction,diag_correction_sq,diag_excess]
  push_cast
  ring

end Pinching

end AncientKRF.Paper.Isotropic
end
