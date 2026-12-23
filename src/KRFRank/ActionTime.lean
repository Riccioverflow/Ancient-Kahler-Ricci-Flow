import KRFRank.FixedImages

/-! # Composition of rotations and inclusion of fixed components at multiple times -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open TwoPlanes Symmetry DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {e : E → M}


variable {x : M} {A : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M} {t a σ : ℝ}
variable {hk : IsKahler g J}
local notation "Rk" => Module.finrank ℝ E



open DifferentialGeometry.Analysis.ODE

omit [NeZero Rk] [ConnectedSpace M] in
theorem action_add (hk : IsKahler g J) (f : C^∞⟮I₁,M;ℝ⟯) (s t : ℝ) (x : M) :
    action hk f (s+t) x = action hk f t (action hk f s x) :=
  curveAt_add _ ((rotation hk f).contMDiff.of_le (by decide)) (rotation_complete hk f) x s t

omit [NeZero Rk] [ConnectedSpace M] in
theorem action_component (hx : x ∈ fixedComponent (action hk f t) p) (s : ℝ) :
    action hk f s x ∈ fixedComponent (action hk f t) p := by
  let γ (u : ℝ) := action hk f u x
  have hc : Continuous γ := (Orbit.speed (rotation_complete hk f) x).1.continuous
  refine fixed_path hx hc (curveAt_zero _ (rotation_complete hk f) x) ?_ s
  intro u
  unfold γ
  rw [← action_add,add_comm,action_add,fixed_apply hx]

omit [NeZero Rk] [ConnectedSpace M] in
theorem fixed_multiple (hfix : action hk f t p = p) (hx : x ∈ fixedComponent (action hk f t) p) (k : ℕ) :
    x ∈ fixedComponent (action hk f (k*t)) p := by
  let S := fixedComponent (action hk f t) p
  have hp : p ∈ S := fixed_mem hfix
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hp ?_ hx
  intro y hy
  change action hk f (k*t) y = y
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact curveAt_zero _ (rotation_complete hk f) y
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,action_add,ih]
    exact fixed_apply hy


end AncientKRF.Soliton
end
