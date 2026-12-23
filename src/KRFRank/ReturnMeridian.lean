import KRFRank.MeridianFamily

/-! # A second exponential parametrization based at the opposite pole -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities
open Soliton
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open TensorNabla TensorNabla.Regularity

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}


open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation


open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
local notation "Rk" => Module.finrank ℝ E
open DifferentialGeometry.Geometry.Geodesic.Equation
variable {b c k t : ℝ} {Y Z : ∀ t, TangentSpace I (γ t)}

local notation "V" => velocity (I := I) γ
local notation "W" => (fun t => J (γ t) (V t))

variable {f : ℝ → ℝ → M} {p q : M}
local notation "speed" => velocity (I := I)
local notation "T" => Real.pi / k
variable [NeZero (Module.finrank ℝ E)]



variable {P : M → E → M}
local notation "Q" => f 0 T
local notation "Z₀" => (-(speed (f 0) T : E))

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
theorem RoundFan.opposite_line (h : RoundFan g J k p f) :
    MaxLine g J (x := Q) Z₀ (k^2) := by
  have hu := (h.max_line 0 T).turn (a := -1) (b := 0) (by norm_num)
  rw [neg_one_smul,zero_smul,add_zero] at hu
  exact hu

theorem RoundFan.opposite_direction (h : RoundFan g J k p f) (θ : ℝ) :
    phaseVector J Q Z₀ θ = -(speed (f (-θ)) T : E) := by
  let v : E := speed (f 0) T
  let L := complexAxis J Q
  have he : (speed (f (-θ)) T : E) = Real.cos (-θ) • v - Real.sin (-θ) • L v :=
    h.terminal (-θ)
  change Real.cos θ • (-v) + Real.sin θ • L (-v) = _
  rw [he,Real.cos_neg,Real.sin_neg,neg_smul,sub_neg_eq_add,map_neg,
    smul_neg,smul_neg,neg_add]

theorem RoundFan.returning [T2Space (TangentBundle I M)]
    (h : RoundFan g J k p f) (he : CompleteExp g P) (θ s : ℝ) :
    meridians P J Q Z₀ θ s = f (-θ) (T-s) := by
  rw [he.reverse (h.ray (-θ)) (h.geo (-θ)),meridians,h.opposite_direction]
  exact congrArg (fun a => P a (s • (-(speed (f (-θ)) T : E)))) (h.opposite (-θ)).symm


end AncientKRF.TwoPlanes
end
