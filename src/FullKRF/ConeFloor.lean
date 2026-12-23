import FullKRF.ConeRicci
import FullKRF.ConeIdentity

/-! # Ricci pinching forced by a lower bound on the deformed curvature -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Pinching
variable [DecidableEq ι] {R : Form ι} {l : ι → ℝ} {s r : ℝ} {i j : ι}

theorem product_entry (h : ι → ℝ) (hne : i ≠ j) :
    (product h).sec (unit i) (unit j) = h i + h j := by
  simp only [Form.sec,unit_real,product,kn,diag_entry,dot_unit]
  simp [unit,hne]

theorem real_component_lower (hc : (deformed R l s).PositiveCone) (hne : i ≠ j) :
    s * (l i + l j) - s^2 * tr l ≤ R.sec (unit i) (unit j) := by
  have hh := hc (unit i) (unit j)
  simp only [Form.sec,deformed,difference] at hh
  rw [Complex.sub_re] at hh
  change 0 ≤ R.sec (unit i) (unit j) - (product (correction l s)).sec (unit i) (unit j) at hh
  rw [product_entry _ hne,correction,correction] at hh
  linarith only [hh]

theorem ric_entry (he : ric R = diag l) (i : ι) :
    ∑ j, R.sec (unit i) (unit j) = l i := by
  have hh : ric R (unit i) (unit i) = (l i : ℂ) := by simp only [he,diag_entry,ite_true]
  simpa only [ric,Form.sec,unit_real,Complex.re_sum,Complex.ofReal_re] using congrArg Complex.re hh

theorem ricci_floor (he : ric R = diag l) (hc : (deformed R l s).PositiveCone)
    (hs : (Fintype.card ι : ℝ) * s < 1) (ht : 0 < tr l)
    (hl : ∀ j, r * tr l ≤ l j) (hz : l i = r * tr l)
    (hr : ∑ j, l j * R.sec (unit i) (unit j) ≤ r * tr (l^2)) : s ≤ r := by
  by_contra! hh
  refine hr.not_gt (ricci_rate hs hh ht hl ((ric_entry he i).trans hz) ?_)
  intro j hj
  have hne : i ≠ j := by
    intro heq
    rw [← heq,hz] at hj
    exact lt_irrefl _ hj
  rw [← hz]
  exact real_component_lower hc hne

end Pinching

end AncientKRF.Paper.Isotropic
end
