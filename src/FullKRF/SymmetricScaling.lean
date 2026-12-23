import FullKRF.NormalDirections

/-! # Homogeneity of the symmetric Einstein equations -/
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


theorem Algebraic.scale (h : Algebraic B R) (a : ℝ) : Algebraic B (a • R) := by
  refine ⟨fun x y => (generators B).smul_mem a (h.skew x y),?_,?_⟩
  · intro x y
    change a • R x y = -(a • R y x)
    rw [h.alt x y,smul_neg]
  · intro x y z
    simp only [LinearMap.smul_apply,← smul_add,h.bianchi,smul_zero]

theorem SymmetricData.scale {c : ℝ} (h : SymmetricData B R c) (a : ℝ) :
    SymmetricData B (a • R) (a*c) := by
  refine ⟨h.toAlgebraic.scale a,?_,?_⟩
  · intro x y
    have he : actionMap V (R x y) R = 0 := by
      rw [actionMap_apply]
      exact deriv_zero_iff.mpr (h.invariant x y)
    apply deriv_zero_iff.mp
    rw [← actionMap_apply]
    change actionMap V (a • R x y) (a • R) = 0
    rw [map_smul,map_smul,LinearMap.smul_apply,he,smul_zero,smul_zero]
  · intro x y
    rw [← ric_eq,map_smul,ric_eq,h.ricci,smul_eq_mul,mul_assoc]

end Rigidity

end Paper
end AncientKRF
end
