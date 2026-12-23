import FullKRF.SkewContraction

/-! # The induced action on the space of linear maps is skew adjoint -/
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

def lift (A : Module.End ℝ V) (D : Module.End ℝ W) :
    Module.End ℝ (V →ₗ[ℝ] W) :=
  LinearMap.llcomp ℝ V W W D - (LinearMap.llcomp ℝ V V W).flip A

theorem lift_apply (A : Module.End ℝ V) (D : Module.End ℝ W) (L : V →ₗ[ℝ] W) :
    lift A D L = D.comp L - L.comp A := rfl

theorem lift_skew [DecidableEq ι] (e : Module.Basis ι ℝ V)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hb : B.IsSymm) (ha : Skew B A)
    {C : LinearMap.BilinForm ℝ W} {D : Module.End ℝ W} (hd : Skew C D) :
    Skew (homForm e C) (lift A D) := by
  intro L M
  have hx : homForm e C (D.comp L) M = -homForm e C L (D.comp M) := by
    rw [homForm_apply,homForm_apply,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hd _ _
  rw [lift_apply,lift_apply,map_sub,LinearMap.sub_apply,map_sub,hx,
    skew_input e he hb ha,neg_sub']

end Rigidity

end Paper
end AncientKRF
end
