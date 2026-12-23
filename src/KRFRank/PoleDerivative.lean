import KRFRank.AngleVariation
import KRFOrbit.Fixed

/-! # Mixed variation at a common point of all meridians -/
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

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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

variable {f : ℝ → ℝ → M} {p : M}

omit [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] [I.Boundaryless] in
theorem GeodesicFan.pole_derivative_zero (h : GeodesicFan g f) (hp : ∀ θ, f θ t = p) :
    HasDerivAt (fun a => (velocity (I := I) (f a) t : E))
      (covDerivAlong g (f 0) (angleField I f 0) t : E) 0 := by
  let W' := fun a => velocity (I := I) (f a) t
  have hw : ContMDiff Iᵣ I.tangent 2
      (fun a => (⟨f a t,W' a⟩ : TangentBundle I M)) :=
    ContMDiff.tangentMap_const_apply (f := f) h.regular t (1:ℝ) (by decide)
  have hh := Orbit.fixed_deriv g (γ := fun a => f a t) (p := p) (funext hp) W' hw 0
  exact hh.congr_deriv (FirstVariation.commute_ds_dt_intrinsic g f h.variation t)

omit [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] [I.Boundaryless] in
theorem GeodesicFan.pole_derivative (h : GeodesicFan g f) (hp : ∀ θ, f θ t = p) (θ : ℝ) :
    HasDerivAt (fun a => (velocity (I := I) (f a) t : E))
      (covDerivAlong g (f θ) (angleField I f θ) t : E) θ := by
  have hd := (h.shift θ).pole_derivative_zero (p := p) (t := t) (fun a => hp (a+θ))
  have he : (fun t => (angleField I (fun s => f (s+θ)) 0 t : E)) =
      fun t => (angleField I f θ t : E) := funext (h.derivative_shift θ)
  change HasDerivAt (fun a => (velocity (I := I) (f (a+θ)) t : E))
    (covDerivAlong g (f (0+θ)) (fun s => (angleField I (fun a => f (a+θ)) 0 s : E)) t : E) 0 at hd
  rw [he,zero_add] at hd
  have hh : HasDerivAt (fun a => (velocity (I := I) (f (a+θ)) t : E))
      (covDerivAlong g (f θ) (angleField I f θ) t : E) (θ-θ) := by
    rw [sub_self]
    exact hd
  have hf := hh.scomp (h := fun r : ℝ => r - θ) θ ((hasDerivAt_id' θ).sub_const θ)
  rw [one_smul] at hf
  let u := fun a => (velocity (I := I) (f a) t : E)
  apply hf.congr_of_eventuallyEq
  exact Eventually.of_forall fun a => congrArg u (sub_add_cancel a θ).symm

end AncientKRF.TwoPlanes
end
