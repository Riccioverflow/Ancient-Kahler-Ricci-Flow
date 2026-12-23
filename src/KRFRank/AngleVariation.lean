import KRFRank.JacobiInterval
import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Variation

/-! # The angular field of a smooth family of geodesics -/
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

open FirstVariation

structure GeodesicFan (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) : Prop where
  regular : ContMDiff (ModelWithCorners.prod Iᵣ Iᵣ) I ∞ (Function.uncurry f)
  geo : ∀ θ, IsGeodesic g (f θ)

variable {f : ℝ → ℝ → M}

def angleField (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (f : ℝ → ℝ → M) (θ t : ℝ) : TangentSpace I (f θ t) :=
  mfderiv Iᵣ I (fun s => f s t) θ (1 : ℝ)

omit [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] [I.Boundaryless] in
theorem GeodesicFan.ray (h : GeodesicFan g f) (θ : ℝ) : ContMDiff Iᵣ I ∞ (f θ) :=
  h.regular.comp (contMDiff_const.prodMk contMDiff_id)

omit [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] [I.Boundaryless] in
theorem GeodesicFan.circle (h : GeodesicFan g f) (t : ℝ) :
    ContMDiff Iᵣ I ∞ (fun θ => f θ t) :=
  h.regular.comp (contMDiff_id.prodMk contMDiff_const)

omit [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] [I.Boundaryless] in
theorem GeodesicFan.shift (h : GeodesicFan g f) (θ : ℝ) :
    GeodesicFan g (fun s => f (s+θ)) :=
  ⟨h.regular.comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd),
    fun _ => h.geo _⟩

omit [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] [I.Boundaryless] in
theorem GeodesicFan.derivative_shift (h : GeodesicFan g f) (θ t : ℝ) :
    angleField I (fun s => f (s+θ)) 0 t = angleField I f θ t := by
  let u := fun s : ℝ => s+θ
  have hu : HasDerivAt u 1 0 := (hasDerivAt_id' 0).add_const θ
  have he : mfderiv Iᵣ Iᵣ u 0 (1:ℝ) = (1:ℝ) := by
    rw [mfderiv_eq_fderiv,hu.hasFDerivAt.fderiv]
    simp
    rfl
  have hd := mfderiv_comp_apply 0 ((h.circle t).mdifferentiable (by decide) (u 0))
    hu.differentiableAt.mdifferentiableAt (1:ℝ)
  rw [he,show u 0 = θ from zero_add _] at hd
  exact hd

omit [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] [I.Boundaryless] in
theorem GeodesicFan.variation (h : GeodesicFan g f) :
    Coordinates.IsSmoothVariation (I := I) f :=
  h.regular.of_le (by decide)

omit [BoundarylessManifold I M] [CompleteSpace E] in
theorem GeodesicFan.jacobi (h : GeodesicFan g f) (θ : ℝ) :
    JacobiLine g (f θ) (angleField I f θ) := by
  have hz (a : ℝ → ℝ → M) (ha : GeodesicFan g a) :
      JacobiLine g (a 0) (angleField I a 0) := by
    refine ⟨variationField_chartRep_differentiableAt (I := I) a ha.variation,
      variationField_covDeriv_chartRep_differentiableAt (I := I) g a ha.variation,?_⟩
    exact fun t => Jacobi.isJacobiAt_variationField_of_covDerivAlong_velocity_eq_zero
      g a ha.variation t (fun s => (velocity_stationary (ha.ray s) (ha.geo s) t).2)
  have he : (fun t => (angleField I (fun s => f (s+θ)) 0 t : E)) =
      fun t => (angleField I f θ t : E) := funext (h.derivative_shift θ)
  have hh := hz _ (h.shift θ)
  change JacobiLine g (f (0+θ)) (fun t => (angleField I (fun s => f (s+θ)) 0 t : E)) at hh
  rw [he,zero_add] at hh
  exact hh

end AncientKRF.TwoPlanes
end
