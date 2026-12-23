import FullKRF.SymmetricTransport

/-! # Orthogonal identification of curvature tensors -/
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


def FrameMatch (B : LinearMap.BilinForm ℝ V) (R T : Operator V) : Prop :=
  ∃ U : V ≃ₗ[ℝ] V, (∀ x y, B (U x) (U y) = B x y) ∧
    ∀ x y z, U (R x y z) = T (U x) (U y) (U z)

theorem FrameMatch.of_move (U : V ≃ₗ[ℝ] V)
    (hu : ∀ x y, B (U x) (U y) = B x y) (ht : move U R = T) : FrameMatch B R T := by
  refine ⟨U,hu,?_⟩
  intro x y z
  rw [← ht, move_apply,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

theorem FrameMatch.symm (h : FrameMatch B R T) : FrameMatch B T R := by
  obtain ⟨U,hu,ht⟩ := h
  refine ⟨U.symm,?_,?_⟩
  · intro x y
    rw [← hu,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  · intro x y z
    apply U.injective
    rw [LinearEquiv.apply_symm_apply,ht,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem FrameMatch.trans {S : Operator V} (h : FrameMatch B R S) (k : FrameMatch B S T) :
    FrameMatch B R T := by
  obtain ⟨U,hu,hs⟩ := h
  obtain ⟨D,hd,ht⟩ := k
  refine ⟨U.trans D,?_,?_⟩
  · intro x y
    simp only [LinearEquiv.trans_apply,hd,hu]
  · intro x y z
    simp only [LinearEquiv.trans_apply,hs,ht]

end Rigidity

end Paper
end AncientKRF
end
