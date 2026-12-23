import FullKRF.AdjointTrace
import FullKRF.TraceMetric
import Mathlib.Tactic.Linarith

/-! # Adjoint trace inequality for parallel algebraic curvature -/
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


variable [DecidableEq ι] [FiniteDimensional ℝ V]

theorem action_bound (e : Module.Basis ι ℝ V)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v)
    (hs : ∀ x y, Skew B (R x y))
    (ha : ∀ x y, R x y = -R y x) (hd : Invariant R)
    (hb : ∀ x y z, R x y z + R y z x + R z x y = 0) (x y : V) :
    ∑ i, B (R x y (e i)) (R x y (e i)) ≤
      trace ℝ V (ricEnd R (R x y y) x) - trace ℝ V (ricEnd R (R x y x) y) := by
  have h := adjoint_nonpos B (span R) e he hp (skew_span B R hs) (action R x y)
    (action_apply R ha hd x y)
  rw [trace_action R ha hd hb x y] at h
  rw [← trace_sq B e he (hs x y)]
  linarith only [h]

end CurvatureTrace

end Paper
end AncientKRF
end
