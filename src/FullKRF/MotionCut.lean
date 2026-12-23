import FullKRF.MotionMixed
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # A truncated squared distance detecting short and long displacements -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Conjugacy
set_option maxHeartbeats 850000

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Motion
open Metric
variable {X : Type*} [MetricSpace X]


open scoped ContDiff

def profile (r s : ℝ) := (1 - Real.smoothTransition ((s-r^2) / r^2)) * (2*r^2-s)

theorem profile_smooth (r : ℝ) : ContDiff ℝ ∞ (profile r) := by
  unfold profile
  exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))).mul (contDiff_const.sub contDiff_id)

variable {r s : ℝ}

theorem profile_low (h : s ≤ r^2) : profile r s = 2*r^2 - s := by
  rw [profile,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _)),sub_zero,one_mul]

theorem profile_high (hr : 0 < r) (h : 2*r^2 ≤ s) : profile r s = 0 := by
  rw [profile,Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr
    (by linarith)),sub_self,zero_mul]

theorem profile_middle (hr : 0 < r) (h : r^2 ≤ s) : profile r s ≤ r^2 := by
  rcases le_total (2*r^2) s with hh|hh
  · exact (profile_high hr hh).trans_le (sq_nonneg _)
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hh)
    (sub_le_self _ (Real.smoothTransition.nonneg _))).trans (by linarith)

def Extends (X : Type*) [MetricSpace X] (r : ℝ) : Prop :=
  ∀ x y : X, 0 < dist x y → dist x y < r →
    ∃ z, dist x z = r ∧ dist y z ≤ r - dist x y

variable [CompactSpace X]

theorem detector (hr : 0 < r) (h : Extends X r) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : X, ∃ z, dist x y ≤ C *
      |profile r (dist x z ^ 2) - profile r (dist y z ^ 2)| := by
  obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
  let C := max (1/r) (D/r^2)
  have h₀ : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨C,h₀,fun x y => ?_⟩
  rcases lt_or_ge (dist x y) r with hd|hd
  · by_cases he : x = y
    · subst y; exact ⟨x,by simp⟩
    obtain ⟨z,hz,hu⟩ := h x y (dist_pos.mpr he) hd
    have ha : dist y z ≤ r := hu.trans (sub_le_self _ dist_nonneg)
    refine ⟨z,?_⟩
    rw [hz,profile_low le_rfl,profile_low (pow_le_pow_left₀ dist_nonneg ha 2)]
    have h₁ : dist x y * r ≤ r^2 - dist y z ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hu hr.le,
        mul_le_mul_of_nonneg_left ha (dist_nonneg (x := y) (y := z))]
    calc
      _ = 1 / r * (dist x y * r) := by field_simp
      _ ≤ _ := mul_le_mul (le_max_left _ _)
        (by linarith [neg_le_abs (2*r^2-r^2-(2*r^2-dist y z^2))])
        (mul_nonneg dist_nonneg hr.le) h₀.le
  · refine ⟨x,?_⟩
    rw [dist_self,zero_pow (by decide : 2 ≠ 0),profile_low (sq_nonneg r),dist_comm y x]
    have hm := profile_middle hr (pow_le_pow_left₀ hr.le hd 2)
    have he : r^2 ≤ |2*r^2-0-profile r (dist x y ^ 2)| :=
      le_trans (by linarith) (le_abs_self _)
    exact (hD (mem_univ x) (mem_univ y)).trans
      ((div_mul_cancel₀ D (by positivity : r^2 ≠ 0)).symm.trans_le
        (mul_le_mul (le_max_right _ _) he (sq_nonneg _) h₀.le))

end Motion

end Conjugacy

end Paper
end AncientKRF
end
