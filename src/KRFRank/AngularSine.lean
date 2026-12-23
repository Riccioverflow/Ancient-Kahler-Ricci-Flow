import KRFRank.RoundGeodesic
import KRFRank.JacobiSine

/-! # Determination of the angular Jacobi field by its initial data -/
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



variable [NeZero (Module.finrank ℝ E)]

theorem RoundMaximum.angular (h : RoundMaximum g J k) (hc : ContMDiff Iᵣ I ∞ γ)
    (hg : IsGeodesic g γ) (h₀ : MaxLine g J (V 0) (k^2)) (hy : JacobiLine g γ Y)
    (hz : Y 0 = 0) (hd : covDerivAlong g γ Y 0 = J (γ 0) (V 0)) (ht : 0 ≤ t) :
    Y t = sineScale k t • J (γ t) (V t) := by
  have hp := stationary_turn h.kahler hc hg
  have hs : JacobiLine g γ (sineField k W) :=
    sineField_jacobi h.positive hp (fun s => (h.transport hc hg h₀ s).radial)
  refine hy.unique hs h.kahler hc ?_ ?_ ht
  · simp [hz,sineField,sineScale]
  rw [sineField_cov h.positive hp,hd,mul_zero,Real.cos_zero,one_smul]

theorem RoundMaximum.angular_cov (h : RoundMaximum g J k) (hc : ContMDiff Iᵣ I ∞ γ)
    (hg : IsGeodesic g γ) (h₀ : MaxLine g J (V 0) (k^2)) (hy : JacobiLine g γ Y)
    (hz : Y 0 = 0) (hd : covDerivAlong g γ Y 0 = J (γ 0) (V 0)) (ht : 0 < t) :
    covDerivAlong g γ Y t = Real.cos (k*t) • J (γ t) (V t) := by
  have he : Y =ᶠ[𝓝 t] sineField k W := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact h.angular hc hg h₀ hy hz hd hs.le
  refine Eq.trans ?_ (sineField_cov h.positive (stationary_turn h.kahler hc hg) t)
  apply Construction.covDerivAlong_congr_of_eventuallyEq
  exact he


end AncientKRF.TwoPlanes
end
