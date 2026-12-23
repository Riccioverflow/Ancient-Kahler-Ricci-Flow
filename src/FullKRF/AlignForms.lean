import FullKRF.ChangeInner
import FullKRF.FrameMatch

/-! # Orthogonal identifications via chosen orthonormal bases -/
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


omit [Fintype ι] in
theorem align_forms {C : LinearMap.BilinForm ℝ V} [DecidableEq ι]
    {e f : Module.Basis ι ℝ V}
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hf : ∀ i j, C (f i) (f j) = if i = j then 1 else 0) :
    ∃ U : V ≃ₗ[ℝ] V, ∀ x y, C (U x) (U y) = B x y := by
  let U := e.equiv f (Equiv.refl ι)
  have hu : C.compl₁₂ U.toLinearMap U.toLinearMap = B := by
    apply e.ext
    intro i
    apply e.ext
    intro j
    change C (U (e i)) (U (e j)) = _
    simp only [U,Module.Basis.equiv_apply,Equiv.refl_apply,he,hf]
  exact ⟨U,fun x y => DFunLike.congr_fun (DFunLike.congr_fun hu x) y⟩

theorem frame_of_aligned {C D : LinearMap.BilinForm ℝ V} (P Q : V ≃ₗ[ℝ] V)
    (hP : ∀ x y, B (P x) (P y) = C x y)
    (hQ : ∀ x y, B (Q x) (Q y) = D x y)
    (h : FrameMatch B (move P R) (move Q T)) :
    ∃ U : V ≃ₗ[ℝ] V, (∀ x y, D (U x) (U y) = C x y) ∧
      ∀ x y z, U (R x y z) = T (U x) (U y) (U z) := by
  obtain ⟨L,hL,hR⟩ := h
  refine ⟨(P.trans L).trans Q.symm,?_,?_⟩
  · intro x y
    simp only [LinearEquiv.trans_apply]
    rw [← hQ,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hL,hP]
  intro x y z
  have hh := hR (P x) (P y) (P z)
  simp only [move_apply,LinearEquiv.symm_apply_apply] at hh
  simp only [LinearEquiv.trans_apply,hh,LinearEquiv.symm_apply_apply]

end Rigidity

end Paper
end AncientKRF
end
