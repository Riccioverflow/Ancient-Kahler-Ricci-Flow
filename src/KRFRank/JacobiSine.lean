import KRFRank.JacobiInterval

/-! # The sine Jacobi field in a parallel eigendirection -/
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



def sineScale (k t : ℝ) := Real.sin (k*t) / k

theorem sineScale_deriv (hk : 0 < k) (t : ℝ) :
    HasDerivAt (sineScale k) (Real.cos (k*t)) t := by
  have hd := (((hasDerivAt_id' t).const_mul k).sin).div_const k
  rw [mul_one,mul_div_cancel_right₀ _ hk.ne'] at hd
  exact hd

theorem cosScale_deriv (k t : ℝ) :
    HasDerivAt (fun s => Real.cos (k*s)) (-Real.sin (k*t)*k) t := by
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul k).cos

def sineField (k : ℝ) (Y : ∀ t, TangentSpace I (γ t)) (t : ℝ) : TangentSpace I (γ t) :=
  sineScale k t • Y t

omit [I.Boundaryless] [T2Space M] [CompleteSpace E] [BoundarylessManifold I M] in
theorem sineField_cov (hk : 0 < k) (hp : ∀ t, Stationary g γ Y t) (t : ℝ) :
    covDerivAlong g γ (sineField k Y) t = Real.cos (k*t) • Y t := by
  unfold sineField
  rw [covDerivAlong_smulFun g γ (sineScale k) Y t (sineScale_deriv hk t).differentiableAt
    (hp t).1,(sineScale_deriv hk t).deriv,(hp t).2,smul_zero,add_zero]

theorem sineField_jacobi (hk : 0 < k) (hp : ∀ t, Stationary g γ Y t)
    (he : ∀ t, riemannOp (leviCivitaConnection g) (γ t) (Y t)
        (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t) = k^2 • Y t) :
    JacobiLine g γ (sineField k Y) := by
  have hd := funext (sineField_cov hk hp)
  constructor
  · intro t
    unfold sineField
    rw [chartRepAt_smulFun]
    exact (sineScale_deriv hk t).differentiableAt.smul (hp t).1
  · intro t
    rw [hd,chartRepAt_smulFun]
    exact (cosScale_deriv k t).differentiableAt.smul (hp t).1
  intro t
  unfold Jacobi.IsJacobiAt
  rw [hd,covDerivAlong_smulFun g γ (fun s => Real.cos (k*s)) Y t
    (cosScale_deriv k t).differentiableAt (hp t).1,
    (cosScale_deriv k t).deriv,(hp t).2,smul_zero,add_zero,sineField,
    map_smul,smul_apply,smul_apply,
    he t,smul_smul,← add_smul]
  have hz : -Real.sin (k*t)*k + sineScale k t * k^2 = 0 := by
    unfold sineScale
    field_simp
    ring
  rw [hz,zero_smul]


end AncientKRF.TwoPlanes
end
