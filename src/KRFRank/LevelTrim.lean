import KRFRank.EndPolynomial
import KRFRank.SmoothParameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # A cutoff at one end of the potential interval -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace AncientKRF.Soliton
set_option maxHeartbeats 650000


def endTrim (σ a b : ℝ) (k l : ℕ) (ε x : ℝ) :=
  endPoly a b k l x * (1 - Real.smoothTransition (2 * (σ * (x-a) / ε) - 1))

theorem endTrim_smooth (σ a b : ℝ) (k l : ℕ) (ε : ℝ) :
    ContDiff ℝ ∞ (endTrim σ a b k l ε) := by
  exact (endPoly_smooth a b k l).mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp
      (show ContDiff ℝ ∞ (fun x => 2 * (σ * (x-a) / ε) - 1) by fun_prop)))

variable {σ a b ε x : ℝ}

theorem endTrim_inner (k l : ℕ) (hε : 0 < ε) (hx : σ*(x-a) < ε/2) :
    endTrim σ a b k l ε x = endPoly a b k l x := by
  have h : σ*(x-a)/ε < 1/2 := (div_lt_iff₀ hε).mpr (by linarith only [hx])
  rw [endTrim,Real.smoothTransition.zero_of_nonpos (by linarith only [h]),sub_zero,mul_one]

theorem endTrim_outer (k l : ℕ) (hε : 0 < ε) (hx : ε < σ*(x-a)) :
    endTrim σ a b k l ε x = 0 := by
  have h := (one_lt_div hε).mpr hx
  rw [endTrim,Real.smoothTransition.one_of_one_le (by linarith only [h]),sub_self,mul_zero]

theorem endTrim_vanish (k l m : ℕ) (hε : 0 < ε) (hx : ε < σ*(x-a)) :
    iteratedDeriv m (endTrim σ a b k l ε) x = 0 := by
  have h : endTrim σ a b k l ε =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const
      (show Continuous (fun t : ℝ => σ * (t-a)) by fun_prop)).mem_nhds hx] with t ht
    exact endTrim_outer k l hε ht
  rw [h.iteratedDeriv_eq]
  simp

theorem rescale_deriv (F : ℝ → ℝ) (hf : ContDiff ℝ ∞ F) (a c x : ℝ) (m : ℕ) :
    iteratedDeriv m (fun z => F (a+c*z)) x = c^m * iteratedDeriv m F (a+c*x) := by
  have h : ContDiff ℝ m (fun t => F (a+t)) :=
    (hf.comp (show ContDiff ℝ ∞ (fun t : ℝ => a+t) by fun_prop)).of_le (by simp)
  exact (congrFun (iteratedDeriv_comp_const_mul h c) x).trans
    (congrArg (c^m * ·) (congrFun (iteratedDeriv_comp_const_add m F a) (c*x)))

theorem trim_change (hσ : σ^2 = 1) (hε : 0 < ε) (a b : ℝ) (k l : ℕ) (z : ℝ) :
    endTrim σ a b k l ε (a+σ*ε*z) =
      ε^k * ((σ*z)^k * (a+σ*ε*z-b)^l * (1 - Real.smoothTransition (2*z-1))) := by
  have he : σ * (a + σ*ε*z - a) / ε = z := by
    rw [div_eq_iff hε.ne']
    linear_combination ε*z*hσ
  rw [endTrim,he,endPoly,show a+σ*ε*z-a = ε*(σ*z) by ring,mul_pow]
  ring

end AncientKRF.Soliton
end
