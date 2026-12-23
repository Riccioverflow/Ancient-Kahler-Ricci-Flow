import FullKRF.TensorForm

/-! # The orbit differential as a bilinear map, restricted to the orthogonal Lie algebra -/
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


def generators (B : LinearMap.BilinForm ℝ V) : Submodule ℝ (Module.End ℝ V) where
  carrier := {A | Skew B A}
  zero_mem' := by
    intro x y
    simp
  add_mem' := by
    intro A D h k x y
    simp only [LinearMap.add_apply,map_add]
    rw [show B (A x) y = -B x (A y) from h x y,
      show B (D x) y = -B x (D y) from k x y]
    ring
  smul_mem' := by
    intro r A h x y
    simp only [LinearMap.smul_apply,map_smul]
    rw [show B (A x) y = -B x (A y) from h x y,smul_neg]

def actionMap (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Module.End ℝ V →ₗ[ℝ] Module.End ℝ (Operator V) where
  toFun A := lift A (lift A (lift A A))
  map_add' := by
    intro A D
    apply LinearMap.ext
    intro S
    change lift (A+D) _ S = lift A _ S + lift D _ S
    rw [← deriv_lift,← deriv_lift,← deriv_lift]
    ext x y z
    simp only [deriv_apply,LinearMap.add_apply,LinearMap.sub_apply,mul_apply_eq_comp,map_add]
    abel
  map_smul' := by
    intro r A
    apply LinearMap.ext
    intro S
    change lift (r • A) _ S = r • lift A _ S
    rw [← deriv_lift,← deriv_lift]
    ext x y z
    simp only [deriv_apply,LinearMap.add_apply,LinearMap.sub_apply,mul_apply_eq_comp,
      LinearMap.smul_apply,map_smul,smul_sub,smul_add]

theorem actionMap_apply (A : Module.End ℝ V) (R : Operator V) :
    actionMap V A R = deriv A R := (deriv_lift A R).symm

def orbitMap (B : LinearMap.BilinForm ℝ V) (R : Operator V) :
    generators B →ₗ[ℝ] Operator V :=
  ((actionMap V).flip R).comp (generators B).subtype

theorem orbitMap_apply (X : generators B) :
    orbitMap B R X = deriv X.val R := actionMap_apply _ _

end Rigidity

end Paper
end AncientKRF
end
