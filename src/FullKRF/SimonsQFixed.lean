import FullKRF.SimonsQBianchi

/-! # Contraction with an invariant tensor depends only on the Einstein constant -/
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

theorem mixed_comm (hs : System H) (hr : Curvature H R) (ht : Curvature H S)
    (e : OrthonormalBasis ι ℝ V) (x y z w : V) :
    mixed e R S x y z w =
    ∑ i, ⟪(R x (e i) * S y (e i) - S y (e i) * R x (e i)) z,w⟫ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,inner_sub_left,
    hs.skew (hr.mem x (e i)) (S y (e i) z) w,hs.skew (ht.mem y (e i)) (R x (e i) z) w,
    real_inner_comm (S y (e i) z)]
  ring

theorem fixed_product (hs : System H) (hr : Curvature H R) (ht : Curvature H S)
    (hf : ∀ a b, Fixes S (R a b)) (he : ric e R = c • (1 : EndV))
    (x y z w : V) :
    form (product e R S) x y z w = 2*c * form S x y z w := by
  have hm : mixed e R S x y z w =
      -(∑ i, ⟪R x (e i) y,S z w (e i)⟫) + c * form S x y z w := by
    rw [mixed_comm hs hr ht]
    have hw (i) : ⟪S (R x (e i) y) (e i) z,w⟫ = -⟪R x (e i) y,S z w (e i)⟫ := by
      rw [ht.swap,hs.skew (ht.mem _ _)]
    simp only [hf x (e _) y,LinearMap.add_apply,inner_add_left,hw,
      Finset.sum_add_distrib,Finset.sum_neg_distrib]
    have hv := LinearMap.congr_fun he x
    rw [ric_apply,LinearMap.smul_apply,one_apply_eq_self] at hv
    rw [← sum_inner,← LinearMap.sum_apply,← map_sum,hv,map_smul,LinearMap.smul_apply,
      real_inner_smul_left,ht.alt y x,LinearMap.neg_apply,inner_neg_left,form]
  have hh := half hs ht hr e z w x y
  have hq : sqPart e S R z w x y = sqPart e R S x y z w :=
    Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  rw [hq] at hh
  conv_lhs at hh =>
    rhs; arg 2; ext i; rw [real_inner_comm]
  rw [form_product hs hr ht,hm]
  linarith only [hh]

end Reaction

end AncientKRF.Paper.Simons
end
