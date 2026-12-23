import KRFRank.FastSlice

/-! # The real eigenspaces of the soliton Hessian -/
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
open Symmetry TwoPlanes DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Rk" => Module.finrank ℝ E
open DifferentialGeometry.Analysis.ODE
variable {σ a : ℝ}

variable [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M]

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Operator

variable {hk : IsKahler g J} {t : ℝ} {x : M} {r : ℝ}


def weightSpace (g : SmoothRiemannianMetric I₁ M) (p : M) (a : ℝ) :
    Submodule ℝ (TangentSpace I₁ p) :=
    { carrier := {v | Weight g p v a}
      zero_mem' := by
        change Weight g p 0 a
        rw [Weight,map_zero,smul_zero]
      add_mem' := fun {u v} hu hv => by
        change Weight g p u a at hu
        change Weight g p v a at hv
        change Weight g p (u+v) a
        rw [Weight,map_add,hu,hv,smul_add]
      smul_mem' := fun r v hv => by
        change Weight g p v a at hv
        change Weight g p (r • v) a
        rw [Weight,map_smul,hv,smul_comm] }

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [CompactSpace M]
  [ConnectedSpace M] in
theorem weight_mem {v : TangentSpace I₁ p} :
    v ∈ weightSpace g p a ↔ Weight g p v a := Iff.rfl

def criticalLevel (g : SmoothRiemannianMetric I₁ M) (f : C^∞⟮I₁,M;ℝ⟯) (a : ℝ) : Set M :=
  {x | gradFun g f x = 0 ∧ f x = a}

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
theorem criticalLevel_compact (hk : IsKahler g J) (f : C^∞⟮I₁,M;ℝ⟯) (a : ℝ) :
    IsCompact (criticalLevel g f a) :=
  (critical_compact hk f).inter_right (isClosed_eq f.contMDiff.continuous continuous_const)

end AncientKRF.Soliton
end
