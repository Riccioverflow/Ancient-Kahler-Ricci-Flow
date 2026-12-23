import KRFRank.FixedTime
import DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.IntrinsicDerivative
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Velocity

/-! # Radial maps of a complete metric and reversal of their meridians -/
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

structure CompleteExp (g : SmoothRiemannianMetric I M) (P : M → E → M) : Prop where
  regular : ∀ p, ContMDiff 𝓘(ℝ,E) I ∞ (P p)
  center : ∀ p, P p 0 = p
  differential : ∀ p, (mfderiv 𝓘(ℝ,E) I (P p) 0 : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E
  geodesic : ∀ p v, IsGeodesic g (fun t : ℝ => P p (t • v))
  speed : ∀ p v, (velocity (I := I) (fun t : ℝ => P p (t • v)) 0 : E) = v

variable {P : M → E → M}

omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem CompleteExp.reverse [T2Space (TangentBundle I M)]
    (h : CompleteExp g P) (hc : ContMDiff Iᵣ I ∞ γ) (hg : IsGeodesic g γ) (b t : ℝ) :
    γ (b-t) = P (γ b) (t • (-(velocity (I := I) γ b : E))) := by
  let u : E := -(velocity (I := I) γ b : E)
  let σ := fun s : ℝ => γ (b-s)
  let η := fun s : ℝ => P (γ b) (s • u)
  have hs : IsGeodesic g σ := by
    intro s
    simpa only [neg_one_mul,neg_add_eq_sub] using hasGeodesicEquationAt_comp_affine
      (c := -1) (d := b) (t := s) (hg (-1*s+b))
  have hi : σ 0 = η 0 := by simp [σ,η,h.center]
  have hd : HasMFDerivAt Iᵣ Iᵣ (fun s : ℝ => b-s) 0 (-(ContinuousLinearMap.id ℝ ℝ)) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id (0:ℝ)).const_sub b)
  have hv : (velocity (I := I) σ 0 : E) = u := by
    have hd' := ((hc.mdifferentiable (by decide) (b-0)).hasMFDerivAt.comp 0 hd).mfderiv
    have hl : (velocity (I := I) σ 0 : E) = mfderiv Iᵣ I γ (b-0) (-(1:ℝ)) :=
      congrArg (fun L => L 1) hd'
    rw [hl,sub_zero,map_neg]
  have he : σ = η := Intrinsic.Geodesic.isGeodesic_eq_of_initial g hs (h.geodesic _ _)
    (hc.continuous.comp (continuous_const.sub continuous_id))
    ((h.regular _).continuous.comp (continuous_id.smul continuous_const)) hi
    (hv.trans (h.speed _ _).symm)
  exact congrFun he t

end AncientKRF.TwoPlanes
end
