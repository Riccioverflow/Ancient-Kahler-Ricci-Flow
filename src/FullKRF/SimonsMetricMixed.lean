import FullKRF.SimonsMetricAd

/-! # Mixed adjoint trace identity for locally symmetric curvature -/
noncomputable section
namespace AncientKRF.Paper.Simons
open Rigidity CurvatureTrace
open scoped RealInnerProductSpace
set_option maxHeartbeats 330000
set_option backward.isDefEq.respectTransparency true

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "EndV" => Module.End ℝ V
local notation "𝓡" => Rigidity.Operator V
variable {H : Submodule ℝ (Module.End ℝ V)}
    {R T : Rigidity.Operator V} {A B : Module.End ℝ V} {x y z w : V}
    {U : Submodule ℝ (Rigidity.Operator V)} {E : Submodule ℝ V}

open LinearMap
variable {ι : Type*} [Fintype ι] {c : ℝ} {S : Rigidity.Operator V}

local notation "𝔥" => CurvatureTrace.span S

theorem mixed_action (ha : ∀ x y, S x y = -S y x)
    (hb : ∀ x y z, S x y z + S y z x + S z x y = 0)
    (h : System (CurvatureTrace.span S)) (X : 𝔥) (hf : Fixes S X.val) (x y : V) :
    (CurvatureTrace.act S x).comp ((h.adjointMap X).comp (raise S y)) -
      (CurvatureTrace.act S y).comp ((h.adjointMap X).comp (raise S x)) =
      ricEnd S (X.val x) y - ricEnd S (X.val y) x - S x y * X.val := by
  have hr (z : V) : (h.adjointMap X).comp (raise S z) =
      raise S (X.val z) + (raise S z).comp X.val := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (hf z v)
  rw [hr,hr]
  apply LinearMap.ext
  intro v
  change S (X.val y) v x + S y (X.val v) x - (S (X.val x) v y + S x (X.val v) y) =
    -(S (X.val x) v y) - -(S (X.val y) v x) - S x y (X.val v)
  have he := hb x y (X.val v)
  rw [ha (X.val v) x,LinearMap.neg_apply] at he
  rw [show S x y (X.val v) = -(S y (X.val v) x) + S x (X.val v) y from by
    rw [eq_neg_add_iff_add_eq,add_comm]
    exact eq_neg_of_add_eq_zero_left he |>.trans (neg_neg _)]
  abel

theorem mixed_trace [FiniteDimensional ℝ V] (ha : ∀ x y, S x y = -S y x)
    (hb : ∀ x y z, S x y z + S y z x + S z x y = 0)
    (h : System (CurvatureTrace.span S)) (X : 𝔥) (hf : Fixes S X.val) (x y : V) :
    trace ℝ 𝔥 (h.adjointMap X * action S x y) =
      trace ℝ V (ricEnd S (X.val x) y) - trace ℝ V (ricEnd S (X.val y) x) -
        trace ℝ V (S x y * X.val) := by
  change trace ℝ 𝔥 ((h.adjointMap X).comp ((raise S y).comp (CurvatureTrace.act S x) -
    (raise S x).comp (CurvatureTrace.act S y))) = _
  rw [comp_sub,← comp_assoc,← comp_assoc,map_sub,trace_comp_comm' (CurvatureTrace.act S x),
    trace_comp_comm' (CurvatureTrace.act S y),← map_sub,mixed_action ha hb h X hf,map_sub,map_sub]

end AncientKRF.Paper.Simons
end
