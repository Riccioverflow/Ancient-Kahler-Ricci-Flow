import FullKRF.SimonsSystem

/-! # Infinitesimal action on the space of algebraic curvature operators -/
noncomputable section
namespace AncientKRF.Paper.Simons
open Rigidity CurvatureTrace
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "EndV" => Module.End ℝ V
local notation "𝓡" => Rigidity.Operator V
variable {H : Submodule ℝ (Module.End ℝ V)}
    {R T : Rigidity.Operator V} {A B : Module.End ℝ V} {x y z w : V}
    {U : Submodule ℝ (Rigidity.Operator V)} {E : Submodule ℝ V}


def act (A : EndV) (R : 𝓡) : 𝓡 :=
  LinearMap.mk₂ ℝ (fun x y => A * R x y - R x y * A - R (A x) y - R x (A y))
    (by intros; simp only [map_add,LinearMap.add_apply,mul_add,add_mul]; abel)
    (by intros; simp only [map_smul,LinearMap.smul_apply,smul_mul_assoc,mul_smul_comm,smul_sub])
    (by intros; simp only [map_add,mul_add,add_mul]; abel)
    (by intros; simp only [map_smul,smul_mul_assoc,mul_smul_comm,smul_sub])

theorem act_eval (A : EndV) (R : 𝓡) (x y z : V) :
    act A R x y z = A (R x y z) - R x y (A z) - R (A x) y z - R x (A y) z := rfl

theorem act_eq_zero : act A R = 0 ↔ Fixes R A := by
  constructor
  · intro h x y
    have he : A * R x y - R x y * A - R (A x) y - R x (A y) = 0 :=
      DFunLike.congr_fun (DFunLike.congr_fun h x) y
    exact sub_eq_zero.mp ((sub_add_eq_sub_sub _ _ _).trans he)
  intro h
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change A * R x y - R x y * A - R (A x) y - R x (A y) = 0
  rw [h,add_sub_cancel_left,sub_self]

theorem act_add_left (A B : EndV) (R : 𝓡) : act (A+B) R = act A R + act B R := by
  ext x y z
  simp only [act_eval,LinearMap.add_apply,map_add]
  abel

theorem act_smul_left (r : ℝ) (A : EndV) (R : 𝓡) : act (r • A) R = r • act A R := by
  ext x y z
  simp only [act_eval,LinearMap.smul_apply,map_smul,smul_sub]

theorem act_comm (A B : EndV) (R : 𝓡) :
    act (A*B-B*A) R = act A (act B R) - act B (act A R) := by
  ext x y z
  simp only [act_eval,LinearMap.sub_apply,mul_apply_eq_comp,map_sub]
  abel

structure Family (H : Submodule ℝ EndV) (U : Submodule ℝ 𝓡) : Prop where
  good : ∀ ⦃R⦄, R ∈ U → Curvature H R
  stable : ∀ ⦃A⦄, A ∈ H → ∀ ⦃R⦄, R ∈ U → act A R ∈ U


end AncientKRF.Paper.Simons
end
