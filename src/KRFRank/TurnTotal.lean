import KRFRank.EvenTurns
import Mathlib.Algebra.BigOperators.Field

/-! # A trace difference is an even multiple of the frequency -/
noncomputable section
open Finset
namespace AncientKRF.Soliton
set_option maxHeartbeats 760000
variable {ι : Type*} [DecidableEq ι] {V : Finset ι} {a b : ι → ℝ} {r : ℝ}

variable [Fintype ι]

theorem turn_total (hr : 0 < r)
    (ha : Newton.Paired a univ) (hb : Newton.Paired b univ)
    (σ : Equiv.Perm ι) (hc : ∀ i, Real.cos ((b (σ i)-a i)*(2*Real.pi/r)) = 1) :
    ∃ k : ℤ, ∑ i, a i - ∑ i, b i = 2 * k * r := by
  obtain ⟨s,hs⟩ := ha.even_sum (fun z => ⌊z/r⌋)
  obtain ⟨t,ht⟩ := hb.even_sum (fun z => ⌊z/r⌋)
  have hh := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl fun i _ =>
    phase_quotient (hc i)
  rw [sum_sub_distrib,sum_sub_distrib,Equiv.sum_comp σ (fun j => b j / r),
    Equiv.sum_comp σ (fun j => (⌊b j/r⌋ : ℝ)),← Finset.sum_div,← Finset.sum_div,
    ← Int.cast_sum,← Int.cast_sum,hs,ht] at hh
  refine ⟨s-t,?_⟩
  rw [← sub_div,div_eq_iff hr.ne'] at hh
  push_cast at hh ⊢
  linarith only [hh]

theorem nat_of_positive_turn {a b : ℝ} (hr : 0 < r) (hl : a < b)
    (ht : ∃ k : ℤ, b-a = 2*k*r) : ∃ d : ℕ, 0 < d ∧ b-a = 2*d*r := by
  obtain ⟨k,hk⟩ := ht
  have hn : 0 < (k:ℝ) :=
    pos_of_mul_pos_right (pos_of_mul_pos_left (hk ▸ sub_pos.mpr hl : 0 < 2*(k:ℝ)*r) hr.le)
      (by norm_num)
  have hk' : 0 < k := by exact_mod_cast hn
  lift k to ℕ using hk'.le
  exact ⟨k,by exact_mod_cast hk',by simpa using hk⟩

end AncientKRF.Soliton
end
