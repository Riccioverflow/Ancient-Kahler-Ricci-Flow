import FullKRF.ConeTrace

/-! # Ricci eigenvalue inequality for the same deformation -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Pinching
variable {l K : ι → ℝ} {s r : ℝ}

theorem trace_cs (l : ι → ℝ) : (tr l)^2 ≤ Fintype.card ι * tr (l^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) l
  simpa only [tr,Pi.pow_apply,one_pow,one_mul,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one] using h

theorem strict_gap (hs : (Fintype.card ι:ℝ) * s < 1) (hr : r < s)
    (ht : 0 < tr l) :
    (r+s-Fintype.card ι*s*r) * (tr l)^2 < tr (l^2) := by
  have hn : (Fintype.card ι : ℝ)*r < 1 :=
    (mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg _)).trans_lt hs
  have he : (Fintype.card ι : ℝ)*(r+s-Fintype.card ι*s*r) < 1 := by
    nlinarith only [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hn)]
  have hp := mul_lt_mul_of_pos_right he (sq_pos_of_pos ht)
  by_contra! hh
  linarith only [hp,trace_cs l,mul_le_mul_of_nonneg_left hh
    (show (0:ℝ) ≤ Fintype.card ι by positivity)]

theorem ricci_rate (hs : (Fintype.card ι:ℝ) * s < 1) (hr : r < s)
    (ht : 0 < tr l) (hl : ∀ i, r * tr l ≤ l i)
    (hk : ∑ i, K i = r * tr l)
    (hc : ∀ i, r * tr l < l i → s * (r * tr l + l i) - s^2 * tr l ≤ K i) :
    r * tr (l^2) < ∑ i, l i * K i := by
  have h (i) : s * (l^2) i - (s^2 * tr l) * l i +
      ((s^2*r - s*r^2) * tr l ^ 2) + (r * tr l) * K i ≤ l i * K i := by
    have hh : (s * (r * tr l + l i) - s^2 * tr l)*(l i - r * tr l) ≤
        K i * (l i - r * tr l) := by
      rcases (hl i).eq_or_lt with he|he
      · rw [he,sub_self,mul_zero,mul_zero]
      exact mul_le_mul_of_nonneg_right (hc i he) (sub_nonneg.mpr he.le)
    rw [Pi.pow_apply]
    linarith only [hh]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum,hk] at hh
  have hx := mul_pos (sub_pos.mpr hr) (sub_pos.mpr (strict_gap hs hr ht))
  unfold tr at hx hh ⊢
  linarith only [hx,hh]

end Pinching

end AncientKRF.Paper.Isotropic
end
