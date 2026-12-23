import FullKRF.CurvatureStabilizer

/-! # Infinitesimal change of coordinates on a curvature tensor -/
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


def deriv (A : Module.End ℝ V) (R : Operator V) : Operator V :=
  LinearMap.mk₂ ℝ (fun x y => A * R x y - R x y * A - (R (A x) y + R x (A y)))
    (by intros; simp only [map_add,LinearMap.add_apply,mul_add,add_mul]; abel)
    (by intros; simp only [map_smul,LinearMap.smul_apply,smul_mul_assoc,mul_smul_comm,
      smul_sub,smul_add])
    (by intros; simp only [map_add,mul_add,add_mul]; abel)
    (by intros; simp only [map_smul,smul_mul_assoc,mul_smul_comm,
      smul_sub,smul_add])

theorem deriv_apply (A : Module.End ℝ V) (R : Operator V) (x y : V) :
    deriv A R x y = A * R x y - R x y * A - (R (A x) y + R x (A y)) := rfl

theorem deriv_zero_iff : deriv A R = 0 ↔ Fixes R A := by
  constructor
  · intro h x y
    exact sub_eq_zero.mp (congrArg (fun F : Operator V => F x y) h)
  · intro h
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact sub_eq_zero.mpr (h x y)

theorem skew_bracket (h : Skew B A) (k : Skew B D) : Skew B (A * D - D * A) := by
  intro x y
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,map_sub]
  rw [h,k,k,h]
  ring

theorem deriv_bracket (A D : Module.End ℝ V) (R : Operator V) :
    deriv A (deriv D R) - deriv D (deriv A R) = deriv (A*D-D*A) R := by
  ext x y z
  simp only [deriv_apply,LinearMap.sub_apply,LinearMap.add_apply,mul_apply_eq_comp,
    map_add,map_sub]
  abel

end Rigidity

end Paper
end AncientKRF
end
