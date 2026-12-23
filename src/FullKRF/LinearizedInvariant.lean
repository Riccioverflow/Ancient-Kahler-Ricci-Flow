import FullKRF.TensorAction

/-! # Orthogonality to the infinitesimal orbit forces separate invariance in the linearized identity -/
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


theorem deriv_zero_right (A : Module.End ℝ V) : deriv A (0 : Operator V) = 0 := by
  ext x y z
  simp [deriv_apply]

theorem separate_fixes {H : LinearMap.BilinForm ℝ (Operator V)}
    (hp : ∀ U, U ≠ 0 → 0 < H U U)
    (hs : ∀ X, Skew B X → ∀ U W, H (deriv X U) W = -H U (deriv X W))
    (ha : Skew B A) (hd : Skew B D) (hf : Fixes R A)
    (hlin : deriv A T + deriv D R = 0)
    (ho : ∀ X, Skew B X → H T (deriv X R) = 0) :
    Fixes T A ∧ Fixes R D := by
  have he := deriv_bracket A D R
  rw [deriv_zero_iff.mpr hf,deriv_zero_right,sub_zero] at he
  have hz := hs A ha T (deriv D R)
  rw [he,ho _ (skew_bracket ha hd),neg_zero,eq_neg_of_add_eq_zero_left hlin,
    map_neg,LinearMap.neg_apply,neg_eq_zero] at hz
  have hw : deriv D R = 0 := by
    by_contra hn
    exact (ne_of_gt (hp _ hn)) hz
  rw [hw,add_zero] at hlin
  exact ⟨deriv_zero_iff.mp hlin,deriv_zero_iff.mp hw⟩

end Rigidity

end Paper
end AncientKRF
end
