import FullKRF.SimonsQProduct

/-! # The first Bianchi identity for the curvature reaction -/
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

theorem half (hs : System H) (hr : Curvature H R) (ht : Curvature H S)
    (e : OrthonormalBasis ι ℝ V) (x y z w : V) :
    2 * (∑ i, ⟪R x y (e i),S z (e i) w⟫) = sqPart e R S x y z w := by
  have h := congrArg (fun u => ⟪u,w⟫) (ht.skew_contraction hs (hr.mem x y) e z)
  simp only [inner_add_left,inner_neg_left,sum_inner,hs.skew (ht.mem z (e _)),
    ht.swap (e _) (R x y _),Finset.sum_neg_distrib] at h
  unfold sqPart
  simp_rw [real_inner_comm (S z w _)]
  linarith only [h]

theorem difference (hr : Curvature H R) (x y z : V) :
    R x z y - R y z x = R x y z := by
  have h := hr.cyclic x y z
  rw [hr.alt z x,LinearMap.neg_apply] at h
  linear_combination (norm := abel) -h

theorem cyclic_mix (hr : Curvature H R) (e : OrthonormalBasis ι ℝ V) (x y z w : V) :
    mixed e R R x y z w + mixed e R R y z x w + mixed e R R z x y w =
    -(∑ i, ⟪R x y (e i),R z (e i) w⟫) - (∑ i, ⟪R y z (e i),R x (e i) w⟫) -
      (∑ i, ⟪R z x (e i),R y (e i) w⟫) := by
  simp only [mixed,← Finset.sum_add_distrib,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← difference hr x y (e i),← difference hr y z (e i),← difference hr z x (e i)]
  simp only [inner_sub_right,real_inner_comm (R x (e i) w),real_inner_comm (R y (e i) w),
    real_inner_comm (R z (e i) w)]
  ring

theorem cyclic (hs : System H) (hr : Curvature H R) (e : OrthonormalBasis ι ℝ V)
    (x y z : V) :
    Q e R x y z + Q e R y z x + Q e R z x y = 0 := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_add_left,inner_add_left,inner_zero_left]
  have he (a b c : V) :
      -⟪Q e R a b c,w⟫ = sqPart e R R a b c w + 2 * mixed e R R a b c w :=
    form_product hs hr hr e a b c w
  linarith only [he x y z,he y z x,he z x y,cyclic_mix hr e x y z w,
    half hs hr hr e x y z w,half hs hr hr e y z x w,half hs hr hr e z x y w]

end Reaction

end AncientKRF.Paper.Simons
end
