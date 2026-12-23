import FullKRF.ConeIdentity
import FullKRF.ConeArea

/-! # Strict inward reaction of the Ricci deformation at a null plane -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Pinching
variable [DecidableEq ι] {R : Form ι} {l : ι → ℝ} {s : ℝ} {z w : Vec ι}

theorem identity_real (hb : Bianchi R) (he : ric R = diag l) (s : ℝ) (z w : Vec ι) :
    (rate R l s (star z) (star w) z w).re = (deformed R l s).reaction z w +
      s * (2 - (Fintype.card ι - 2 : ℝ) * s) *
        (kn (diag (excess l s)) (diag (excess l s)) (star z) (star w) z w).re +
      2 * s^2 * (kn (diag (l^2)) dotProduct (star z) (star w) z w).re -
      s^4 * tr l ^ 2 * (2 * (space ι).sec z w) := by
  rw [identity R l s hb he,kn_one]
  simp only [Complex.add_re,Complex.sub_re,q_sec,← Complex.ofReal_natCast,
    ← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_pow,
    ← Complex.ofReal_sub,Complex.re_ofReal_mul,Form.sec]

theorem lower_rate (hb : Bianchi R) (he : ric R = diag l)
    (hs : 0 ≤ s) (hs' : Fintype.card ι * s ≤ 1) (ht : 0 ≤ tr l)
    (hl : ∀ i, s * tr l ≤ l i)
    (h : (deformed R l s).PositiveCone) (hz : (deformed R l s).sec z w = 0) :
    2*s^4 * tr l ^ 2 * (space ι).sec z w ≤ (rate R l s (star z) (star w) z w).re := by
  have hu (i : ι) : 0 ≤ excess l s i := sub_nonneg.mpr (hl i)
  have hv (i : ι) : (s * tr l)^2 ≤ (l^2) i :=
    pow_le_pow_left₀ (mul_nonneg hs ht) (hl i) 2
  have ha := mul_nonneg (mul_nonneg hs
    (by linarith only [hs,hs'] : 0 ≤ 2 - (Fintype.card ι - 2 : ℝ) * s))
    (kn_nonneg _ _ z w hu hu)
  have hh := mul_le_mul_of_nonneg_left (kn_lower _ z w _ hv)
    (show 0 ≤ 2*s^2 by positivity)
  rw [identity_real hb he]
  linarith only [ha,hh,Form.reaction_at_zero_nonneg h hz]

end Pinching

end AncientKRF.Paper.Isotropic
end
