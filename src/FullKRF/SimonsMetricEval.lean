import FullKRF.SimonsMetricMixed
import FullKRF.SimonsMetricCS
import FullKRF.SimonsMetricPlane

/-! # An invariant Einstein tensor controls evaluations of all its curvature operators -/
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

open LinearMap
variable {ι : Type*} [Fintype ι] {c : ℝ} {S : Rigidity.Operator V}

local notation "𝔥" => CurvatureTrace.span S

theorem metric_generator [FiniteDimensional ℝ V]
    (h : System (CurvatureTrace.span S)) (hr : Curvature (CurvatureTrace.span S) S)
    {e : OrthonormalBasis ι ℝ V} (hi : Invariant S) (he : ric e S = c • (1 : EndV))
    (X : 𝔥) (x y : V) :
    h.metric X (raise S x y) = -(2*c) * ⟪X.val x,y⟫ := by
  classical
  have hA : h.adjointMap (raise S x y) = action S x y := by
    apply LinearMap.ext
    intro Z
    exact Subtype.ext (action_apply S hr.alt hi x y Z).symm
  have hh := mixed_trace hr.alt hr.cyclic h X (span_fixes hi X.property) x y
  rw [hr.trace_ric h e,hr.trace_ric h e,he,LinearMap.smul_apply,LinearMap.smul_apply,
    one_apply_eq_self,one_apply_eq_self,real_inner_smul_left,real_inner_smul_left,
    h.skew X.property y x,real_inner_comm (X.val x) y,
    trace_mul_comm ℝ (S x y)] at hh
  rw [h.metric_apply,hA]
  change -trace ℝ V (X.val * S x y) - trace ℝ 𝔥 (h.adjointMap X * action S x y) = _
  linarith only [hh]

variable [FiniteDimensional ℝ V] {e : OrthonormalBasis ι ℝ V}
variable (h : System (CurvatureTrace.span S)) (hr : Curvature (CurvatureTrace.span S) S)
    (hi : Invariant S) (he : ric e S = c • (1 : Module.End ℝ V))

include hr hi he

theorem metric_eval (X : 𝔥) (x y z w : V) :
    h.metric X (raise S x y + raise S z w) = -(2*c) * twoEval X.val x y z w := by
  rw [map_add,metric_generator h hr hi he,metric_generator h hr hi he,twoEval,mul_add]

theorem metric_self (x y z w : V) :
    h.metric (raise S x y + raise S z w) (raise S x y + raise S z w) =
      2*c * twoWeight S x y z w := by
  rw [metric_eval h hr hi he,twoWeight,neg_mul,mul_neg]
  rfl

theorem twoEval_sq (hc : 0 < c) (X : 𝔥) (x y z w : V) :
    twoEval X.val x y z w ^ 2 ≤ (h.metric X X / (2*c)) * twoWeight S x y z w := by
  have hh := h.metric_sq X (raise S x y + raise S z w)
  rw [metric_eval h hr hi he,metric_self h hr hi he] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (2*c)^2 by positivity)
  refine le_trans (le_of_eq (show (2*c)^2 * twoEval X.val x y z w ^ 2 =
    (-(2*c) * twoEval X.val x y z w) ^ 2 by ring)) (hh.trans_eq ?_)
  field_simp


end AncientKRF.Paper.Simons
end
