import FullKRF.GroupExpansion

/-! # Approximating short line segments by powers of a group element -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Conjugacy
set_option maxHeartbeats 850000

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Expansion
variable (p : Expansion G V) {r ε : ℝ}


def direction (a : G) : V := ‖p.D a‖⁻¹ • p.D a

theorem norm_direction {a : G} (ha : 0 < ‖p.D a‖) : ‖p.direction a‖ = 1 := by
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_cancel₀ ha.ne']

theorem scale_direction {a : G} (ha : 0 < ‖p.D a‖) : ‖p.D a‖ • p.direction a = p.D a :=
  smul_inv_smul₀ ha.ne' _

/-- At a scale t below r, the discretization error is at most one step. -/
theorem walk (hε : 0 < ε) (h : ∀ x y, ‖p.D y‖ ≤ r →
    ‖p.D (x*y) - (p.D x + p.D y)‖ ≤ ε * ‖p.D x‖)
    {a : G} (ha : 0 < ‖p.D a‖) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ r) :
    ∃ b : G, ‖p.D b - t • p.direction a‖ ≤ ε * t + ‖p.D a‖ := by
  let n := ⌊t / ‖p.D a‖⌋₊
  have hn : (n:ℝ)*‖p.D a‖ ≤ t := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg ht ha.le))
  have hs : t < ((n:ℝ)+1)*‖p.D a‖ :=
    (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  refine ⟨a^n,?_⟩
  have he := p.pow_error h a n (hn.trans ht')
  have hh : ‖(n:ℝ) • p.D a - t • p.direction a‖ ≤ ‖p.D a‖ := by
    rw [← p.scale_direction ha,smul_smul,← sub_smul,norm_smul,p.norm_direction ha,
      Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hn),mul_one,norm_smul,p.norm_direction ha,
      Real.norm_eq_abs,abs_of_pos ha,mul_one]
    linarith
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (he.trans (mul_le_mul_of_nonneg_left hn hε.le)) hh)

end Expansion

end Conjugacy

end Paper
end AncientKRF
end
