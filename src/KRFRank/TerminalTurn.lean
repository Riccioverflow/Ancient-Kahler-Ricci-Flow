import KRFRank.RoundFan
import KRFRank.OppositeAngle

/-! # Reversal of the initial angles in the tangent space at the common pole -/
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



theorem RoundFan.terminal_derivative (h : RoundFan g J k p f) (θ : ℝ) :
    HasDerivAt (fun a => (speed (f a) T : E)) (-(J (f 0 T) (speed (f θ) T) : E)) θ := by
  have ht : 0 < T := div_pos Real.pi_pos h.maximum.positive
  have hd := h.toGeodesicFan.pole_derivative h.opposite θ
  have hc := h.maximum.angular_cov (h.ray θ) (h.geo θ) (h.launch θ) (h.jacobi θ)
    (h.initial θ).1 (h.initial θ).2 ht
  rw [show k * T = Real.pi from mul_div_cancel₀ _ h.maximum.positive.ne',
    Real.cos_pi,neg_one_smul] at hc
  let L : M → E →ₗ[ℝ] E := fun x => J x
  exact hd.congr_deriv (hc.trans (congrArg (fun y => -L y (speed (f θ) T)) (h.opposite θ)))

theorem RoundFan.terminal (h : RoundFan g J k p f) (θ : ℝ) :
    (speed (f θ) T : E) =
      Real.cos θ • (speed (f 0) T : E) - Real.sin θ • (J (f 0 T) (speed (f 0) T) : E) := by
  let L : E →L[ℝ] E := (J (f 0 T)).toContinuousLinearMap
  exact negative_rotation L (h.maximum.kahler.square (f 0 T))
    (fun a => (speed (f a) T : E)) h.terminal_derivative θ


end AncientKRF.TwoPlanes
end
