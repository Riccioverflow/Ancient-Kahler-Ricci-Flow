import KRFRank.ProlongLimit
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # An exponential curve in a subalgebra closed under commutators -/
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

local notation "Form" => V →L[ℝ] V →L[ℝ] ℝ
variable {G : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] V} {x u y : V}

open NormedSpace
variable {A B : V →L[ℝ] V}

theorem CommutatorClosed.curve (hl : CommutatorClosed L) (ha : A ∈ L) (hb : B ∈ L) :
    ∃ C : ℝ → EndV, C 0 = B ∧ (∀ t, C t ∈ L) ∧
      ∀ t, HasDerivAt C (A * C t - C t * A) t := by
  let D : L →ₗ[ℝ] L :=
    { toFun := fun T => ⟨A * T.val - T.val * A, hl _ ha _ T.property⟩
      map_add' := by
        intro X Y
        apply Subtype.ext
        change A * (X.val + Y.val) - (X.val + Y.val) * A =
          (A * X.val - X.val * A) + (A * Y.val - Y.val * A)
        rw [mul_add,add_mul]
        abel
      map_smul' := by
        intro a X
        apply Subtype.ext
        change A * (a • X.val) - (a • X.val) * A = a • (A * X.val - X.val * A)
        rw [mul_smul_comm,smul_mul_assoc,smul_sub] }
  let T := D.toContinuousLinearMap
  let b : L := ⟨B,hb⟩
  let : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  refine ⟨fun t => (exp (t • T) b).val,?_,fun _ => Subtype.property _,fun t => ?_⟩
  · dsimp only
    rw [zero_smul,exp_zero]
    rfl
  have hd := (hasDerivAt_exp_smul_const' T t).clm_apply (hasDerivAt_const t b)
  rw [map_zero,add_zero] at hd
  exact L.subtypeL.hasFDerivAt.comp_hasDerivAt t hd

theorem CommutatorClosed.conjugate (hl : CommutatorClosed L) (ha : A ∈ L)
    (hb : B ∈ L) (t : ℝ) :
    exp (t • A) * B * exp (t • -A) ∈ L := by
  obtain ⟨C,h₀,hc,hd⟩ := hl.curve ha hb
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let R := fun r : ℝ => exp (r • -A) * C r * exp (r • A)
  have hr (r : ℝ) : HasDerivAt R 0 r := by
    have hh := ((hasDerivAt_exp_smul_const (-A) r).mul (hd r)).mul
      (hasDerivAt_exp_smul_const' A r)
    convert hh using 1
    simp only [Pi.mul_apply,mul_neg,neg_mul,mul_sub,sub_mul,add_mul,mul_assoc]
    abel
  have he := is_const_of_deriv_eq_zero (fun r => (hr r).differentiableAt)
    (fun r => (hr r).deriv) t 0
  dsimp only [R] at he
  rw [h₀,zero_smul,zero_smul,exp_zero,one_mul,mul_one] at he
  have hi : exp (t • A) * exp (t • -A) = 1 := by
    let +nondep : NormedAlgebra ℚ EndV := .restrictScalars ℚ ℝ EndV
    rw [smul_neg,← exp_add_of_commute (Commute.refl _).neg_right,add_neg_cancel,exp_zero]
  rw [← he,← mul_assoc,← mul_assoc,hi,one_mul,mul_assoc,hi,mul_one]
  exact hc t

end AncientKRF.Holonomy
end
