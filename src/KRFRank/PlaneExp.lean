import KRFRank.TangentReflection
import DifferentialGeometry.Geometry.Exponential.Variation.Jacobi
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness

/-! # Exponential coordinates preserve the parallel distributions -/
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
open KahlerIdentities Sectional

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M}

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

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation
variable [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {hn : IsMetricNorm (I := I) g}

omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem exp_radial (hn : IsMetricNorm (I := I) g) (p : M) (u w : E) :
    ∃ Y : ∀ t, TangentSpace I (intrinsicGeodesic g hn p u t),
      RadialField g (intrinsicGeodesic g hn p u) Y ∧
      (covDerivAlong (I := I) g (intrinsicGeodesic g hn p u) Y 0 : E) = w ∧
      (Y 1 : E) = mfderiv 𝓘(ℝ,E) I (fun a : E => expMapIntrinsic g hn p a) u w := by
  let V := fun (s : ℝ) => intrinsicGeodesic g hn p (show TangentSpace I p from u + s • w)
  let c := intrinsicGeodesic g hn p u
  let Y : ∀ t, TangentSpace I (c t) := fun t => mfderiv Iᵣ I (fun s => V s t) 0 (1:ℝ)
  have hv : Comparison.Variation.Coordinates.IsSmoothVariation (I := I) V :=
    (Intrinsic.intrinsicVar_smooth (I := I) g hn p u w).of_le (by decide)
  have hc : V 0 = c := by simp [V,c]
  refine ⟨Y,⟨?_,?_,?_,fun t _ => Variation.intrinsic_jacobi g hn p u w t⟩,
    Variation.intrinsic_jacobi_d0 g hn p u w,Variation.intrinsic_jacobi_one g hn p u w⟩
  · have hz : (fun s => V s 0) = fun _ : ℝ => p := by
      funext s
      exact intrinsicGeodesic_zero g hn p _
    dsimp only [Y]
    rw [hz,mfderiv_const]
    rfl
  · intro t _
    have hh := variationField_chartRep_differentiableAt (I := I) V hv t
    rw [hc] at hh
    exact hh
  intro t _
  have hh := variationField_covDeriv_chartRep_differentiableAt (I := I) g V hv t
  rw [hc] at hh
  exact hh

omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem TangentReflection.exp_commutes (D : TangentReflection g) (h : D.Parallel)
    (hn : IsMetricNorm (I := I) g) (p : M) (u w : E) :
    mfderiv 𝓘(ℝ,E) I (fun a : E => expMapIntrinsic g hn p a) u (D.reflect p w) =
      D.reflect (expMapIntrinsic g hn p u)
        (mfderiv 𝓘(ℝ,E) I (fun a : E => expMapIntrinsic g hn p a) u w) := by
  obtain ⟨Y,hY,dY,eY⟩ := exp_radial hn p u w
  obtain ⟨Z,hZ,dZ,eZ⟩ := exp_radial hn p u (D.reflect p w)
  have hd : (covDerivAlong (I := I) g (intrinsicGeodesic g hn p u) Z 0 : E) =
      D.reflect (intrinsicGeodesic g hn p u 0)
        (covDerivAlong (I := I) g (intrinsicGeodesic g hn p u) Y 0) := by
    let L := fun y => (D.reflect y : E →L[ℝ] E)
    exact dZ.trans (by
      change L p w = L (intrinsicGeodesic g hn p u 0) _
      rw [dY,intrinsicGeodesic_zero])
  have he := h.jacobi (intrinsicGeodesic_contMDiff g hn p u) hY hZ hd 1 ⟨zero_le_one,le_rfl⟩
  exact eZ.symm.trans (he.trans (congrArg (D.reflect (expMapIntrinsic g hn p u)) eY))

end AncientKRF.TwoPlanes
end
