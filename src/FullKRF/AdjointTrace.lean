import FullKRF.TraceMetric
import FullKRF.CurvatureSpan

/-! # A trace identity for invariant curvature tensors -/
noncomputable section
namespace AncientKRF
namespace Paper
namespace CurvatureTrace

open LinearMap
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    (B : LinearMap.BilinForm ℝ V) {A : Module.End ℝ V}

variable (R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V)


def ricEnd (x y : V) : Module.End ℝ V := - (act R y).comp (raise R x)

theorem ricEnd_apply (ha : ∀ x y, R x y = -R y x) (x y v : V) :
    ricEnd R x y v = R v x y := by
  change -(R x v y) = R v x y
  rw [ha x v,show (-(R v x)) y = -R v x y from rfl,neg_neg]

theorem action_raise (ha : ∀ x y, R x y = -R y x) (hd : Invariant R)
    (x y z : V) :
    (action R x y).comp (raise R z) =
      raise R (R x y z) + (raise R z).comp (R x y) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact (action_apply R ha hd x y (raise R z v)).trans (hd x y z v)

theorem action_square (ha : ∀ x y, R x y = -R y x) (hd : Invariant R)
    (hb : ∀ x y z, R x y z + R y z x + R z x y = 0)
    (x y : V) :
    (act R x).comp ((action R x y).comp (raise R y)) -
        (act R y).comp ((action R x y).comp (raise R x)) =
      ricEnd R (R x y x) y - ricEnd R (R x y y) x - R x y * R x y := by
  rw [action_raise R ha hd,action_raise R ha hd]
  apply LinearMap.ext
  intro v
  change R (R x y y) v x + R y (R x y v) x - (R (R x y x) v y + R x (R x y v) y) =
    -(R (R x y x) v y) - -(R (R x y y) v x) - R x y (R x y v)
  have he := hb x y (R x y v)
  rw [ha (R x y v) x,show (-(R x (R x y v))) y = -R x (R x y v) y from rfl] at he
  rw [show R x y (R x y v) = -(R y (R x y v) x) + R x (R x y v) y from by
    rw [eq_neg_add_iff_add_eq,add_comm]
    exact eq_neg_of_add_eq_zero_left he |>.trans (neg_neg _)]
  abel

variable [FiniteDimensional ℝ V]

theorem trace_action (ha : ∀ x y, R x y = -R y x) (hd : Invariant R)
    (hb : ∀ x y z, R x y z + R y z x + R z x y = 0) (x y : V) :
    trace ℝ (span R) (action R x y * action R x y) =
      trace ℝ V (ricEnd R (R x y x) y) - trace ℝ V (ricEnd R (R x y y) x) -
        trace ℝ V (R x y * R x y) := by
  let L := action R x y
  change trace ℝ (span R) (L.comp ((raise R y).comp (act R x) -
    (raise R x).comp (act R y))) = _
  rw [comp_sub,← comp_assoc,← comp_assoc,map_sub,trace_comp_comm' (act R x),trace_comp_comm' (act R y),
    ← map_sub]
  rw [show L = action R x y from rfl,action_square R ha hd hb,map_sub,map_sub]

end CurvatureTrace

end Paper
end AncientKRF
end
