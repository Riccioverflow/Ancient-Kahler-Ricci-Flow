import FullKRF.SymmetricTransport

/-! # Transport between different positive forms on the same model vector space -/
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


theorem SymmetricData.change_inner (U : V ≃ₗ[ℝ] V) {C : LinearMap.BilinForm ℝ V} {c : ℝ} (h : SymmetricData B R c)
    (hu : ∀ x y, C (U x) (U y) = B x y) : SymmetricData C (move U R) c := by
  have he (x y : V) : B (U.symm x) (U.symm y) = C x y := by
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
