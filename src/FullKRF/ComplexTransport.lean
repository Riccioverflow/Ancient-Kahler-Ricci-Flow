import FullKRF.ComplexCentralizer
import FullKRF.SymmetricTransport

/-! # The Kähler curvature identities are equivariant under change of frame -/
noncomputable section
namespace AncientKRF
namespace Paper
open LinearMap CurvatureTrace
namespace Rigidity

set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    {B : LinearMap.BilinForm ℝ V} {A D : Module.End ℝ V}
    {R T : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V}


variable (U : V ≃ₗ[ℝ] V)

theorem conj_eval (A : Module.End ℝ V) (x : V) : U.conj A x = U (A (U.symm x)) := rfl

theorem ParallelJ.transport (h : ParallelJ B R A)
    (hu : ∀ x y, B (U x) (U y) = B x y) :
    ParallelJ B (move U R) (U.conj A) := by
  have he (x y : V) : B (U.symm x) (U.symm y) = B x y := by
    rw [← hu,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  constructor
  · intro x y
    rw [← he,← he x,conj_eval,conj_eval,LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply,h.skew]
  · apply LinearMap.ext
    intro x
    have he' := DFunLike.congr_fun h.square (U.symm x)
    rw [mul_apply_eq_comp,LinearMap.neg_apply,one_apply_eq_self] at he'
    rw [mul_apply_eq_comp,conj_eval,conj_eval,LinearEquiv.symm_apply_apply,he',
      map_neg,LinearEquiv.apply_symm_apply,LinearMap.neg_apply,one_apply_eq_self]
  · intro x y
    apply LinearMap.ext
    intro z
    simp only [mul_apply_eq_comp,conj_eval,move_apply,LinearEquiv.symm_apply_apply]
    exact congrArg U (DFunLike.congr_fun (h.parallel _ _) _)
  · intro x y
    apply LinearMap.ext
    intro z
    simp only [LinearMap.add_apply,move_apply,conj_eval,LinearEquiv.symm_apply_apply,← map_add]
    have he' := DFunLike.congr_fun (h.kahler (U.symm x) (U.symm y)) (U.symm z)
    rw [LinearMap.add_apply,LinearMap.zero_apply] at he'
    rw [he',map_zero,LinearMap.zero_apply]

end Rigidity

end Paper
end AncientKRF
end
