import FullKRF.SimonsQCurvature
import FullKRF.PicTotal

/-! # Agreement of the endomorphism formula with the real reaction used for PIC₂ -/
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

open DifferentialGeometry.Geometry.Curvature
open Isotropic

theorem alg (hs : System H) (hr : Curvature H R) : IsAlgCurvForm (form R) := by
  constructor
  · intro a b y z w
    simp only [form,map_add,LinearMap.add_apply,inner_add_left,neg_add]
  · intro a x y z w
    simp only [form,map_smul,LinearMap.smul_apply,real_inner_smul_left,mul_neg]
  · intro x y z w
    rw [form,form,hr.alt x y,LinearMap.neg_apply,inner_neg_left]
  · intro x y z w
    rw [form,form,hs.skew (hr.mem _ _) z w,real_inner_comm z]
  intro x y z w
  have hh := congrArg (fun v => ⟪v,w⟫) (hr.cyclic x y z)
  simp only [inner_add_left,inner_zero_left] at hh
  unfold form
  linarith only [hh]

theorem pair_term (hr : Curvature H R) (a b x y : V) :
    form R a x b y - form R b x a y = form R a b x y := by
  rw [form,form,form,← difference hr a b x,inner_sub_left]
  ring

theorem mixed_total (hr : Curvature H R) (e : OrthonormalBasis ι ℝ V)
    (x y z w : V) :
    total e (form R) x y z w =
      (∑ i, ⟪R z w (e i),R x (e i) y⟫) + mixed e R R x y z w := by
  rw [total,mixed,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [contract e (R z w _) _,contract e (R x (e i) z) _,contract e (R x (e i) w) _,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [term,← mul_sub,pair_term hr z w]
  unfold form
  ring

theorem total_Q (hs : System H) (hr : Curvature H R) (e : OrthonormalBasis ι ℝ V) :
    form (Q e R) = fun x y z w => 2 * total e (form R) x y z w := by
  funext x y z w
  rw [Q,form_product hs hr hr,mixed_total hr,two_mul]
  have he : sqPart e R R z w x y = sqPart e R R x y z w :=
    Finset.sum_congr rfl fun i _ => real_inner_comm _ _
  linarith only [half hs hr hr e z w x y,he]

end Reaction

end AncientKRF.Paper.Simons
end
