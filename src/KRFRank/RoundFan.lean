import KRFRank.AngularSine
import KRFRank.PoleDerivative

/-! # The angular derivative and the common antipode of maximal meridians -/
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



variable {f : ℝ → ℝ → M} {p : M}
local notation "speed" => velocity (I := I)

structure RoundFan (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (k : ℝ)
    (p : M) (f : ℝ → ℝ → M) : Prop extends GeodesicFan g f where
  maximum : RoundMaximum g J k
  pole : ∀ θ, f θ 0 = p
  launch : ∀ θ, MaxLine g J (speed (f θ) 0) (k^2)
  turning : ∀ θ, HasDerivAt (fun a => (speed (f a) 0 : E))
    (J (f θ 0) (speed (f θ) 0) : E) θ

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem RoundFan.initial (h : RoundFan g J k p f) (θ : ℝ) :
    angleField I f θ 0 = 0 ∧ covDerivAlong g (f θ) (angleField I f θ) 0 =
      J (f θ 0) (speed (f θ) 0) := by
  refine ⟨?_,(h.toGeodesicFan.pole_derivative h.pole θ).unique (h.turning θ)⟩
  unfold angleField
  rw [funext h.pole,mfderiv_const]
  rfl

omit [BoundarylessManifold I M] in
theorem RoundFan.max_line (h : RoundFan g J k p f) (θ t : ℝ) :
    MaxLine g J (speed (f θ) t) (k^2) :=
  h.maximum.transport (h.ray θ) (h.geo θ) (h.launch θ) t

variable [NeZero (Module.finrank ℝ E)]

theorem RoundFan.angular (h : RoundFan g J k p f) (θ : ℝ) (ht : 0 ≤ t) :
    angleField I f θ t = sineScale k t • J (f θ t) (speed (f θ) t) :=
  h.maximum.angular (h.ray θ) (h.geo θ) (h.launch θ) (h.jacobi θ)
    (h.initial θ).1 (h.initial θ).2 ht

theorem RoundFan.opposite (h : RoundFan g J k p f) (θ : ℝ) :
    f θ (Real.pi/k) = f 0 (Real.pi/k) := by
  let a := Real.pi/k
  have hk := h.maximum.positive
  have hs : sineScale k a = 0 := by
    rw [sineScale,show k*a = Real.pi from mul_div_cancel₀ _ hk.ne',Real.sin_pi,zero_div]
  let c := fun s => f s a
  have hv (s : ℝ) : mfderiv Iᵣ I c s (1:ℝ) = 0 := by
    change angleField I f s a = 0
    rw [h.angular s (div_pos Real.pi_pos hk).le,hs,zero_smul]
  have hd : IsMIntegralCurve (I := I) c (fun _ => 0) := by
    intro s
    have he : mfderiv Iᵣ I c s = 0 := by
      let A : ℝ →L[ℝ] E := mfderiv Iᵣ I c s
      have hz : A 1 = 0 := hv s
      apply ContinuousLinearMap.ext
      intro r
      let d : ℝ := r
      change A d = 0
      exact (congrArg A (mul_one d).symm).trans (by
        rw [← smul_eq_mul,map_smul,hz,smul_zero])
    have hh := ((h.circle a).mdifferentiable (by decide) s).hasMFDerivAt
    change HasMFDerivAt Iᵣ I c s _ at hh
    rw [he] at hh
    convert hh using 1
    ext
    simp
  have he : c = fun _ => c 0 := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)) hd
    (isMIntegralCurve_const (x := c 0) rfl) (t₀ := 0) rfl
  exact congrFun he θ


end AncientKRF.TwoPlanes
end
