import FullKRF.ConeRound

/-! # A weakly PIC₂ curvature form of zero Ricci trace vanishes -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Pinching
variable [DecidableEq ι] {R : Form ι}

theorem vanished (hp : R.PositiveCone) (hr : ∀ z, ric R (star z) z = 0)
    (a b c d : Vec ι) : R.eval a b c d = 0 := by
  have hz (z : Vec ι) (j : ι) : R.sec z (unit j) = 0 := by
    have ht : ∑ i, R.sec z (unit i) = 0 := by
      simpa only [ric,Form.sec,unit_real,Complex.re_sum,Complex.zero_re] using
        congrArg Complex.re (hr z)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp z (unit i))).mp ht j (Finset.mem_univ _)
  have hv (z : Vec ι) : R.eval (star z) b z d = 0 := by
    rw [← R.row₄]
    apply Finset.sum_eq_zero
    intro i _
    have hh : ∀ u, 0 ≤ R.test 0 0 z u := by simpa [Form.test] using hp z
    have hh' : R.test 0 0 z (unit i) = 0 := by simp [Form.test,hz]
    have he : R.eval (star z) b z (unit i) = 0 := by
      simpa [Form.pair] using Form.pair_vanish hh hh' (star b)
    rw [he,zero_mul]
  have h := hv (star a + c)
  have hi := hv (star a + Complex.I • c)
  simp only [star_add,star_smul,star_star,Complex.star_def,Complex.conj_I,
    R.add₁,R.add₃,R.smul₁,R.smul₃] at h hi
  have h₁ := hv (star a)
  rw [star_star] at h₁
  have hs : Complex.I * R.eval a b c d = 0 := by
    linear_combination Complex.I / 2 * (h - h₁ - hv c) +
      1/2 * (hi - h₁ + Complex.I^2 * hv c)
  exact (mul_eq_zero.mp hs).resolve_left Complex.I_ne_zero

theorem round_eval {r k : ℝ} (hc : (lowered R k).PositiveCone)
    (hr : ric R = diag (fun _ => r)) (hk : r = ((Fintype.card ι:ℝ)-1)*k)
    (a b c d : Vec ι) : R.eval a b c d =
      (k:ℂ) * ((a ⬝ᵥ c)*(b ⬝ᵥ d) - (a ⬝ᵥ d)*(b ⬝ᵥ c)) := by
  have ht (z) : ric (lowered R k) (star z) z = 0 := by
    rw [show ric (lowered R k) (star z) z =
      ric R (star z) z - ric (product (fun _ => k/2)) (star z) z from
        by simp only [ric,lowered,difference,Finset.sum_sub_distrib]]
    rw [hr,hk,ric_product,tr_const,diag_const,diag_const]
    push_cast
    ring
  have hh := vanished hc ht a b c d
  simp only [lowered,difference,product,kn,diag_const,Complex.ofReal_div,Complex.ofReal_ofNat] at hh
  linear_combination hh

end Pinching

end AncientKRF.Paper.Isotropic
end
