import FullKRF.TensorAction
import FullKRF.HomSkew

/-! # Simultaneous change of the three arguments and the output of a tensor -/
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


variable {W : Type*} [AddCommGroup W] [Module ℝ W]

def box : Module.End ℝ V →ₗ[ℝ] Module.End ℝ W →ₗ[ℝ] Module.End ℝ (V →ₗ[ℝ] W) :=
  (LinearMap.llcomp ℝ (V →ₗ[ℝ] W) (V →ₗ[ℝ] W) (V →ₗ[ℝ] W)).compl₁₂
    (LinearMap.llcomp ℝ V V W).flip (LinearMap.llcomp ℝ V W W)

theorem box_apply (A : Module.End ℝ V) (D : Module.End ℝ W) (L : V →ₗ[ℝ] W) (x : V) :
    box A D L x = D (L (A x)) := rfl

theorem box_one : box (1 : Module.End ℝ V) (1 : Module.End ℝ W) = 1 := by
  ext
  rfl

theorem box_deriv (A : Module.End ℝ V) (D : Module.End ℝ W) :
    box (-A) 1 + box 1 D = lift A D := by
  ext L x
  change L (-(A x)) + D (L x) = D (L x) - L (A x)
  rw [map_neg,sub_eq_add_neg,add_comm]

def transform (A D : Module.End ℝ V) (R : Operator V) : Operator V :=
  box D (box D (box D A)) R

theorem transform_apply (A D : Module.End ℝ V) (R : Operator V) (x y z : V) :
    transform A D R x y z = A (R (D x) (D y) (D z)) := rfl

theorem transform_id (R : Operator V) : transform 1 1 R = R := by
  rw [transform,box_one,box_one,box_one]
  rfl

end Rigidity

end Paper
end AncientKRF
end
