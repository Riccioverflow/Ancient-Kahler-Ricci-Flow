import FullKRF.ComplexTransport

/-! # A common target and complex sign give a unitary identification -/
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


def ComplexFrame (B C : LinearMap.BilinForm ℝ V) (R S : Operator V) (A D : Module.End ℝ V) :=
  ∃ U : V ≃ₗ[ℝ] V, (∀ x y, C (U x) (U y) = B x y) ∧
    (∀ x y z, U (R x y z) = S (U x) (U y) (U z)) ∧ ∀ x, U (A x) = D (U x)

theorem common_complex {C H : LinearMap.BilinForm ℝ V} {S : Operator V}
    (P Q : V ≃ₗ[ℝ] V)
    (hp : ∀ x y, H (P x) (P y) = B x y)
    (hq : ∀ x y, H (Q x) (Q y) = C x y)
    (hr : ∀ x y z, P (R x y z) = T (P x) (P y) (P z))
    (hs : ∀ x y z, Q (S x y z) = T (Q x) (Q y) (Q z))
    (hj : P.conj A = Q.conj D) : ComplexFrame B C R S A D := by
  refine ⟨P.trans Q.symm,?_,?_,?_⟩
  · intro x y
    rw [← hq,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply,hp]
  · intro x y z
    apply Q.injective
    simp only [LinearEquiv.trans_apply,hs,LinearEquiv.apply_symm_apply,hr]
  · intro x
    have he := DFunLike.congr_fun hj (P x)
    rw [conj_eval,conj_eval,LinearEquiv.symm_apply_apply] at he
    apply Q.injective
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,he]

end Rigidity

end Paper
end AncientKRF
end
