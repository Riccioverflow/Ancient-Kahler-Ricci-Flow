import FullKRF.TensorForm
import FullKRF.TraceProjection

/-! # Transport of curvature operators through a linear frame -/
noncomputable section
namespace AncientKRF
namespace Paper
open CurvatureTrace Rigidity
set_option maxHeartbeats 630000
variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} [Fintype ι]
namespace Einstein


def back (A : V ≃ₗ[ℝ] W) : Operator W ≃ₗ[ℝ] Operator V :=
  A.symm.arrowCongr (A.symm.arrowCongr (A.symm.arrowCongr A.symm))

theorem back_apply (A : V ≃ₗ[ℝ] W) (R : Operator W) (x y z : V) :
    back A R x y z = A.symm (R (A x) (A y) (A z)) := rfl

theorem back_trans (A : V ≃ₗ[ℝ] W) (B : W ≃ₗ[ℝ] Z) (R : Operator Z) :
    back (A.trans B) R = back A (back B R) := rfl

theorem back_inv (A : V ≃ₗ[ℝ] W) (R : Operator W) : back A.symm (back A R) = R := by
  ext x y z
  simp only [back_apply,LinearEquiv.symm_symm,LinearEquiv.apply_symm_apply]

theorem back_id (R : Operator V) : back (LinearEquiv.refl ℝ V) R = R := rfl

theorem back_span {K : Set (Operator W)} {R : Operator W} (A : V ≃ₗ[ℝ] W)
    (h : R ∈ Submodule.span ℝ K) {L : Submodule ℝ (Operator V)}
    (hL : ∀ T ∈ K, back A T ∈ L) : back A R ∈ L := by
  have hh : Submodule.span ℝ K ≤ L.comap (back A).toLinearMap :=
    Submodule.span_le.mpr (fun T ht => hL T ht)
  exact hh h

theorem back_fixes {R : Operator W} {A : Module.End ℝ W} (h : Fixes R A)
    (B : V ≃ₗ[ℝ] W) : Fixes (back B R) (B.symm.conj A) := by
  intro x y
  apply LinearMap.ext
  intro z
  have hh := DFunLike.congr_fun (h (B x) (B y)) (B z)
  simp only [LinearMap.sub_apply,LinearMap.add_apply,mul_apply_eq_comp] at hh
  apply B.injective
  simp only [LinearMap.sub_apply,LinearMap.add_apply,mul_apply_eq_comp,
    LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,back_apply,LinearEquiv.symm_symm,map_add,map_sub,
    LinearEquiv.apply_symm_apply]
  exact hh

end Einstein

end Paper
end AncientKRF
end
