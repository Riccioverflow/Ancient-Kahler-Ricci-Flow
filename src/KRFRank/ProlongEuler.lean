import KRFRank.Prolongation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp

/-! # Recovering homogeneity from Euler's equation -/
noncomputable section
open scoped ContDiff Topology
open Set Filter
namespace AncientKRF.Holonomy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

local notation "EndV" => V →L[ℝ] V
local notation "df" => fderiv ℝ
variable {L : Submodule ℝ (V →L[ℝ] V)} {d r : ℕ} {P Q : V → V}

namespace Prolong

omit [FiniteDimensional ℝ V] in
theorem radial (h : Prolong L d P) (x : V) {s : ℝ} (hs : 0 < s) :
    P (s • x) = s^(d+1) • P x := by
  let F := fun t : ℝ => (t^(d+1))⁻¹ • P (t • x)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt F 0 t := by
    have h₁ : HasDerivAt (fun t : ℝ => t • x) x t := by
      simpa using (hasDerivAt_id' t).smul_const x
    have h₂ := (h.first (t • x)).comp_hasDerivAt t h₁
    have h₃ := (((hasDerivAt_id' t).fun_pow (d+1)).inv
      (pow_ne_zero (d+1) ht.ne')).smul h₂
    have h₄ := h.euler (t • x)
    rw [map_smul] at h₄
    have h₅ : df P (t • x) x = (t⁻¹ * ((d:ℝ)+1)) • P (t • x) := by
      rw [mul_smul,← h₄,inv_smul_smul₀ ht.ne']
    change HasDerivAt F ((t^(d+1))⁻¹ • df P (t • x) x +
      (-(((d+1 : ℕ) : ℝ) * t^(d+1-1) * 1) / (t^(d+1))^2) • P (t • x)) t at h₃
    rw [h₅,smul_smul,← add_smul] at h₃
    convert h₃ using 1
    rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    have ha : (t^d*t)⁻¹ * ((t⁻¹ : ℝ) * (d+1)) + (-(((d:ℝ)+1) * t^d * 1) / (t^d*t)^2) = 0 := by
      field_simp
      ring
    rw [ha,zero_smul]
  have he : F s = F 1 := isOpen_Ioi.is_const_of_deriv_eq_zero
    (isPreconnected_Ioi (a := (0:ℝ))) (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hs (show (0:ℝ) < 1 from zero_lt_one)
  dsimp only [F] at he
  rw [one_pow,inv_one,one_smul,one_smul] at he
  exact (inv_smul_eq_iff₀ (pow_ne_zero _ hs.ne')).mp he

omit [FiniteDimensional ℝ V] in
theorem zero (h : Prolong L d P) : P 0 = 0 := by
  have ha := (h.euler 0).symm
  rw [map_zero] at ha
  exact (smul_eq_zero.mp ha).resolve_left (by positivity)

end Prolong

end AncientKRF.Holonomy
end
