import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-! # An iterated derivative with prescribed orders of vanishing at two ends -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace AncientKRF.Soliton
set_option maxHeartbeats 650000

def endPoly (a b : ℝ) (k l : ℕ) (x : ℝ) := (x-a)^k * (x-b)^l

theorem endPoly_smooth (a b : ℝ) (k l : ℕ) : ContDiff ℝ ∞ (endPoly a b k l) := by
  unfold endPoly
  fun_prop

theorem endPoly_step (a b : ℝ) (k l : ℕ) :
    deriv (endPoly a b (k+1) (l+1)) = fun x =>
      (k+1:ℝ) * endPoly a b k (l+1) x + (l+1:ℝ) * endPoly a b (k+1) l x := by
  funext x
  have h := (((hasDerivAt_id' x).sub_const a).pow (k+1)).mul
    (((hasDerivAt_id' x).sub_const b).pow (l+1))
  unfold endPoly
  refine h.deriv.trans ?_
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Pi.pow_apply]
  ring

theorem near_top_power (x a : ℝ) (m : ℕ) :
    iteratedDeriv m (fun t => (t-a)^(m+1)) x =
      (m.factorial : ℝ) * ((m+1:ℝ)*(x-a)) := by
  have he : (m+1).descFactorial m = (m+1).factorial := by
    rw [← Nat.descFactorial_self (m+1),Nat.descFactorial_succ,Nat.add_sub_cancel_left,one_mul]
  rw [iteratedDeriv_comp_sub_const m (fun t : ℝ => t^(m+1)) a]
  change iteratedDeriv m (fun t : ℝ => t^(m+1)) (x-a) = _
  rw [iteratedDeriv_pow,
    he,Nat.factorial_succ,Nat.add_sub_cancel_left,pow_one]
  push_cast
  ring

theorem endPoly_top (a b x : ℝ) (m k l : ℕ) (hm : k + l = m + 1) :
    iteratedDeriv m (endPoly a b k l) x =
      (m.factorial : ℝ) * (k*(x-a) + l*(x-b)) := by
  induction m generalizing k l with
  | zero =>
    rcases (show k = 0 ∧ l = 1 ∨ k = 1 ∧ l = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [endPoly]
  | succ m ih =>
    cases k with
    | zero =>
      rw [Nat.zero_add] at hm
      subst l
      unfold endPoly
      simpa using near_top_power x b (m+1)
    | succ k =>
      cases l with
      | zero =>
        have hk : k = m+1 := by omega
        subst k
        unfold endPoly
        simpa using near_top_power x a (m+1)
      | succ l =>
        have h₁ : ContDiffAt ℝ m (fun z => (k+1:ℝ) * endPoly a b k (l+1) z) x :=
          (contDiff_const.mul (endPoly_smooth a b k (l+1))).contDiffAt.of_le (by simp)
        have h₂ : ContDiffAt ℝ m (fun z => (l+1:ℝ) * endPoly a b (k+1) l z) x :=
          (contDiff_const.mul (endPoly_smooth a b (k+1) l)).contDiffAt.of_le (by simp)
        rw [iteratedDeriv_succ',endPoly_step,iteratedDeriv_fun_add h₁ h₂,
          iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,ih k (l+1) (by omega),
          ih (k+1) l (by omega),Nat.factorial_succ]
        have ht : m = k+l := by omega
        rw [ht]
        push_cast
        ring

end AncientKRF.Soliton
end
