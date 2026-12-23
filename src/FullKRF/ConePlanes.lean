import FullKRF.ConeNormal

/-! # Normalized null plane tests for the pinching cone -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Pinching
variable {R : Form ι} {z w : Vec ι} {l : ι → ℝ} {s : ℝ}

theorem Ortho.test (h : Ortho z w) (R : Form ι) (l : ι → ℝ) (s : ℝ) :
    (deformed R l s).sec z w = R.sec z w -
      s * ((diag l (star z) z).re + (diag l (star w) w).re) + s^2 * tr l := by
  have hz : star z ⬝ᵥ z = 1 := by rw [← mass_cast,h.first,Complex.ofReal_one]
  have hw : star w ⬝ᵥ w = 1 := by rw [← mass_cast,h.second,Complex.ofReal_one]
  simp only [deformed,Form.sec,difference,product,h.kn,diag_correction,hz,hw,mul_one,
    Complex.add_re,Complex.sub_re,← Complex.ofReal_ofNat,← Complex.ofReal_mul,
    ← Complex.ofReal_pow,← Complex.ofReal_div,Complex.ofReal_re,Complex.re_ofReal_mul]
  ring

variable [DecidableEq ι]

theorem Ortho.rate (h : Ortho z w) (R : Form ι) (l : ι → ℝ) (s : ℝ) :
    (Pinching.rate R l s (star z) (star w) z w).re = R.reaction z w -
      2 * s * ((weighted R l (star z) z).re + (weighted R l (star w) w).re) +
      2 * s^2 * tr (l^2) := by
  rw [Pinching.rate,kn_one,← Form.sec_cast,h.space,h.kn]
  simp only [Complex.add_re,Complex.sub_re,q_sec,Complex.ofReal_one,mul_one,
    ← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_pow,
    Complex.ofReal_re,Complex.re_ofReal_mul]
  ring

theorem strict_reaction (hb : Bianchi R) (he : ric R = diag l)
    (hs : 0 < s) (hs' : Fintype.card ι * s ≤ 1) (ht : 0 < tr l)
    (hl : ∀ i, s * tr l ≤ l i) (hp : (deformed R l s).PositiveCone)
    (hu : Ortho z w) (hz : (deformed R l s).sec z w = 0) :
    0 < R.reaction z w - 2 * s * ((weighted R l (star z) z).re +
      (weighted R l (star w) w).re) + 2 * s^2 * tr (l^2) := by
  have hh := lower_rate hb he hs.le hs' ht.le hl hp hz
  rw [hu.space,hu.rate] at hh
  exact lt_of_lt_of_le (by positivity) hh

end Pinching

end AncientKRF.Paper.Isotropic
end
