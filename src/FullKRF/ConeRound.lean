import FullKRF.ConePlanes

/-! # Exact reaction for an Einstein form after subtracting constant curvature -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Pinching
variable {R : Form ι} {z w : Vec ι} {k r : ℝ}

def lowered (R : Form ι) (k : ℝ) := difference R (product (fun _ => k/2))

theorem diag_const (c : ℝ) (z w : Vec ι) :
    diag (fun _ => c) z w = (c:ℂ) * (z ⬝ᵥ w) := by
  simp only [diag,act,dotProduct,Finset.mul_sum,mul_assoc]

theorem Ortho.lowered (h : Ortho z w) (R : Form ι) (k : ℝ) :
    (Pinching.lowered R k).sec z w = R.sec z w - k := by
  have hz : star z ⬝ᵥ z = 1 := by rw [← mass_cast,h.first,Complex.ofReal_one]
  have hw : star w ⬝ᵥ w = 1 := by rw [← mass_cast,h.second,Complex.ofReal_one]
  simp only [Pinching.lowered,Form.sec,difference,product,h.kn,diag_const,hz,hw,mul_one,
    Complex.sub_re,Complex.add_re,Complex.ofReal_re]
  ring

variable [DecidableEq ι]

theorem weighted_const (R : Form ι) (c : ℝ) (a b : Vec ι) :
    weighted R (fun _ => c) a b = (c:ℂ) * ric R a b := by
  simp only [weighted,ric,Finset.mul_sum]

omit [DecidableEq ι] in
theorem tr_const (c : ℝ) : tr (fun _ : ι => c) = Fintype.card ι * c := by
  simp only [tr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem lowered_q (hb : Bianchi R) (hr : ric R = diag (fun _ => r))
    (h : Ortho z w) (k : ℝ) :
    q (lowered R k) (star z) (star w) z w = q R (star z) (star w) z w -
      4 * k * (r:ℂ) + 2 * (Fintype.card ι - 1 : ℂ) * (k:ℂ)^2 := by
  have hz : star z ⬝ᵥ z = 1 := by rw [← mass_cast,h.first,Complex.ofReal_one]
  have hw : star w ⬝ᵥ w = 1 := by rw [← mass_cast,h.second,Complex.ofReal_one]
  rw [lowered,subtract_q,cross_product _ hb,q_product]
  simp only [kn,weighted_const,ric_product,hr,diag_const,tr_const,hz,hw,h.rev,h.perp]
  push_cast
  ring

theorem min_sec_bound (hb : Bianchi R) (hr : ric R = diag (fun _ => r))
    (h : Ortho z w) (hk : 0 < k) (hc : (lowered R k).PositiveCone)
    (hz : R.sec z w = k) (hq : R.reaction z w ≤ 2*k*r) :
    r ≤ (Fintype.card ι - 1 : ℝ) * k := by
  have h0 := Form.reaction_at_zero_nonneg hc (by rw [h.lowered,hz,sub_self] :
    (lowered R k).sec z w = 0)
  rw [← q_sec,lowered_q hb hr h] at h0
  have he : 0 ≤ R.reaction z w - 4*k*r + 2*((Fintype.card ι:ℝ)-1)*k^2 := by
    simpa only [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_ofNat,
      ← Complex.ofReal_sub,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.add_re,
      Complex.sub_re,q_sec,Complex.ofReal_re] using h0
  apply le_of_mul_le_mul_left _ hk
  linarith only [hq,he]

end Pinching

end AncientKRF.Paper.Isotropic
end
