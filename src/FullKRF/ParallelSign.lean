import FullKRF.ComplexTransport
import FullKRF.ComplexSign

/-! # A change of orthonormal frame intertwines complex structures up to a sign -/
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


theorem ParallelJ.change_inner  (U : V ≃ₗ[ℝ] V) {C : LinearMap.BilinForm ℝ V}
    (h : ParallelJ B R A)
    (hu : ∀ x y, C (U x) (U y) = B x y) :
    ParallelJ C (move U R) (U.conj A) := by
  have he (x y : V) : B (U.symm x) (U.symm y) = C x y := by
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

theorem ParallelJ.conjugate_sign [FiniteDimensional ℝ V] [DecidableEq ι]
    {C : LinearMap.BilinForm ℝ V} {c : ℝ}
    (a : ParallelJ B R A) (b : ParallelJ C T D) (h : SymmetricData C T c) (hc : c ≠ 0)
    (e : Module.Basis ι ℝ V) (he : ∀ i j, C (e i) (e j) = if i = j then 1 else 0)
    (hp : ∀ v, v ≠ 0 → 0 < C v v) (hs : Simple T) (U : V ≃ₗ[ℝ] V)
    (hg : ∀ x y, C (U x) (U y) = B x y)
    (hr : ∀ x y z, U (R x y z) = T (U x) (U y) (U z)) :
    U.conj A = D ∨ U.conj A = -D := by
  have ht : move U R = T := by
    ext x y z
    rw [move_apply,hr,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  have ha := a.change_inner U hg
  rw [ht] at ha
  exact h.complex_sign hc e he hp hs ha b

end Rigidity

end Paper
end AncientKRF
end
