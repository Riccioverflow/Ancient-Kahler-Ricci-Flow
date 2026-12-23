import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! # Conformality of the inverse stereographic chart -/
noncomputable section
open Metric Module
open scoped RealInnerProductSpace
namespace AncientKRF.Surface
set_option maxHeartbeats 1300000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem stereo_deriv (p x v : E) :
    fderiv ℝ (stereoInvFunAux p) x v =
      (‖x‖ ^ 2 + 4)⁻¹ • ((4:ℝ) • v + (2 * ⟪x,v⟫) • p) +
      ((2 * ⟪x,v⟫) * -((‖x‖ ^ 2 + 4)^2)⁻¹) •
        ((4:ℝ) • x + (‖x‖ ^ 2 - 4) • p) := by
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h1 := (hasFDerivAt_inv (show ‖x‖ ^ 2 + 4 ≠ 0 by positivity)).comp x
    (hn.add_const 4)
  have h2 := ((hasFDerivAt_const (4:ℝ) x).smul (hasFDerivAt_id x)).add
    ((hn.sub_const 4).smul_const p)
  have h := congrArg (fun A : E →L[ℝ] E => A v) (h1.smul h2).fderiv
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.id_apply,innerSL_apply_apply,zero_apply,zero_smul,add_zero,
    id_eq,Function.comp_apply,smul_eq_mul,two_smul,← two_mul] at h
  exact h

/-- The metric factor is the same for all directions in the equatorial plane. -/
theorem stereo_inner {p : E} (hp : ‖p‖ = 1) (x v w : (ℝ ∙ p)ᗮ) :
    ⟪fderiv ℝ (stereoInvFunAux p) x v, fderiv ℝ (stereoInvFunAux p) x w⟫ =
      (4 / (‖x‖ ^ 2 + 4))^2 * ⟪v,w⟫ := by
  have ho (a : (ℝ ∙ p)ᗮ) : ⟪p,(a:E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp a.2
  have ho' (a : (ℝ ∙ p)ᗮ) : ⟪(a:E),p⟫ = 0 := (real_inner_comm _ _).trans (ho a)
  have he : ⟪p,p⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hp,one_pow]
  have hx : ⟪(x:E),x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hv : ⟪(v:E),x⟫ = ⟪(x:E),v⟫ := real_inner_comm _ _
  have hne : ‖x‖ ^ 2 + 4 ≠ 0 := by positivity
  rw [stereo_deriv,stereo_deriv]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    ho,ho',he,hx,hv,Submodule.norm_coe,mul_zero,add_zero,zero_add]
  change _ = (4 / (‖x‖ ^ 2 + 4))^2 * ⟪(v:E),(w:E)⟫
  field_simp
  ring

end AncientKRF.Surface
end
