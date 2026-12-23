import FullKRF.FrameChange

/-! # Orthogonal transport preserves the normalized symmetric curvature equations -/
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

def move (R : Operator V) : Operator V := transform U.toLinearMap U.symm.toLinearMap R

theorem move_apply (R : Operator V) (x y z : V) :
    move U R x y z = U (R (U.symm x) (U.symm y) (U.symm z)) := rfl

theorem move_back (R : Operator V) : move U.symm (move U R) = R := by
  ext x y z
  simp only [move_apply,LinearEquiv.symm_symm,LinearEquiv.symm_apply_apply]

theorem move_fixes (h : Invariant R) : Invariant (move U R) := by
  intro a b x y
  apply LinearMap.ext
  intro z
  have hh := DFunLike.congr_fun (h (U.symm a) (U.symm b) (U.symm x) (U.symm y)) (U.symm z)
  simp only [LinearMap.sub_apply,LinearMap.add_apply,mul_apply_eq_comp,move_apply,
    LinearEquiv.symm_apply_apply,← map_sub,← map_add]
  exact congrArg U hh

theorem SymmetricData.transport {c : ℝ} (h : SymmetricData B R c)
    (hu : ∀ x y, B (U x) (U y) = B x y) : SymmetricData B (move U R) c := by
  have he (x y : V) : B (U.symm x) (U.symm y) = B x y := by
    rw [← hu,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  refine ⟨⟨?_,?_,?_⟩,move_fixes U h.invariant,?_⟩
  · intro x y a b
    rw [← he,← he a,move_apply,move_apply,LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply,h.skew]
  · intro x y
    apply LinearMap.ext
    intro z
    rw [LinearMap.neg_apply,move_apply,move_apply,h.alt,LinearMap.neg_apply,map_neg]
  · intro x y z
    simp only [move_apply,← map_add,h.bianchi,map_zero]
  · intro x y
    have ht : ricEnd (move U R) x y = U.conj (ricEnd R (U.symm x) (U.symm y)) := by
      apply LinearMap.ext
      intro z
      change -U (R (U.symm x) (U.symm z) (U.symm y)) =
        U (-(R (U.symm x) (U.symm z) (U.symm y)))
      rw [map_neg]
    rw [ht,trace_conj',h.ricci,he]

end Rigidity

end Paper
end AncientKRF
end
