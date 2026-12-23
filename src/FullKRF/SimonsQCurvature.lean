import FullKRF.SimonsQBianchi

/-! # Invariance of algebraic curvature tensors with prescribed curvature algebra -/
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

namespace Reaction
variable {ι : Type*} [Fintype ι] {e : OrthonormalBasis ι ℝ V}
    {S : Rigidity.Operator V} {c : ℝ}

theorem contract (e : OrthonormalBasis ι ℝ V) (u v : V) :
    ⟪u,v⟫ = ∑ i, ⟪u,e i⟫ * ⟪v,e i⟫ := by
  conv_lhs => rw [← e.sum_repr' u]
  rw [sum_inner]
  simp only [real_inner_smul_right,real_inner_comm u,real_inner_comm v]

theorem swap_mixed (hr : Curvature H R) (e : OrthonormalBasis ι ℝ V) (x y z w : V) :
    mixed e R R x y z w = mixed e R R z w x y := by
  have he (a b c d : V) : ∑ i, ⟪R a (e i) b,R c (e i) d⟫ =
      ∑ i, ⟪R b (e i) a,R d (e i) c⟫ := by
    conv_lhs => arg 2; ext i; rw [contract e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [contract e]
    exact Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·)
      (hr.swap a (e j) b (e i)) (hr.swap c (e j) d (e i))
  rw [mixed,mixed,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    he x z y w,he x w y z]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => real_inner_comm _ _)

theorem curvature (hs : System H) (hr : Curvature H R) (e : OrthonormalBasis ι ℝ V) :
    Curvature H (Q e R) := by
  refine ⟨valued hs hr hr e,?_,cyclic hs hr e,?_⟩
  · intro x y
    rw [Q,eval,eval,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hr.alt y x,LinearMap.neg_apply,map_neg,two_smul,two_smul]
    abel
  intro x y z w
  apply neg_injective
  change form (product e R R) x y z w = form (product e R R) z w x y
  rw [form_product hs hr hr,form_product hs hr hr,swap_mixed hr]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => real_inner_comm _ _)

end Reaction

end AncientKRF.Paper.Simons
end
