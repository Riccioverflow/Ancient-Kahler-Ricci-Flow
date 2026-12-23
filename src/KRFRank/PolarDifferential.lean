import KRFRank.ReturnMeridian
import KRFRank.ComplexDirection

/-! # Radial and angular derivatives in stereographic coordinates -/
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

variable {P : M → E → M} {a : ℂ → M} {z : ℂ} {r θ : ℝ}
local notation "I₂" => 𝓘(ℝ,ℂ)
local notation "A" => (fun x : ℂ => (mfderiv I₂ I a x : ℂ →L[ℝ] E))


section
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [CompleteSpace E]
  [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M]

theorem curve_complex_derivative (ha : ContMDiff I₂ I ∞ a)
    {d : ℝ → ℂ} {v : ℂ} (hd : HasDerivAt d v t) :
    (speed (a ∘ d) t : E) = A (d t) v := by
  have he : mfderiv Iᵣ I₂ d t (1:ℝ) = v := by
    rw [mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv]
    exact one_smul ℝ v
  have hh := mfderiv_comp_apply t (ha.mdifferentiable (by decide) (d t))
    hd.differentiableAt.mdifferentiableAt (1:ℝ)
  rw [he] at hh
  exact hh

theorem stereo_ray_derivative (ha : ContMDiff I₂ I ∞ a)
    (hf : ContMDiff Iᵣ I ∞ (f θ))
    (he : ∀ s : ℝ, 0 < s → a (s • unitPhase θ) = f θ (sphereRadius k s)) (hr : 0 < r) :
    A (r • unitPhase θ) (r • unitPhase θ) =
      (r * sphereSlope k r) • (speed (f θ) (sphereRadius k r) : E) := by
  let d := fun s : ℝ => s • unitPhase θ
  have hd : HasDerivAt d (unitPhase θ) r := by
    exact ((hasDerivAt_id' r).smul_const (unitPhase θ)).congr_deriv (one_smul ℝ _)
  have eq : a ∘ d =ᶠ[𝓝 r] f θ ∘ sphereRadius k := by
    filter_upwards [lt_mem_nhds hr] with s hs using he s hs
  have hv : (speed (a ∘ d) r : E) = speed (f θ ∘ sphereRadius k) r :=
    congrArg (fun L : ℝ →L[ℝ] E => L 1) (eq.mfderiv_eq (I := Iᵣ) (I' := I))
  have hs := sphereRadius_deriv k r
  have hh := mfderiv_comp_apply r (hf.mdifferentiable (by decide) (sphereRadius k r))
    hs.differentiableAt.mdifferentiableAt (1:ℝ)
  have hb : mfderiv Iᵣ Iᵣ (sphereRadius k) r (1:ℝ) = sphereSlope k r • (1:ℝ) := by
    rw [mfderiv_eq_fderiv,hs.hasFDerivAt.fderiv]
    simp
    exact one_mul (sphereSlope k r)
  rw [hb,map_smul] at hh
  change (A (d r)) (r • unitPhase θ) = _
  rw [map_smul,← curve_complex_derivative (I := I) ha hd,hv,mul_smul]
  exact congrArg (fun w : E => r • w) hh

theorem stereo_circle_derivative (ha : ContMDiff I₂ I ∞ a)
    (he : ∀ α : ℝ, a (r • unitPhase α) = f α t) (θ : ℝ) :
    A (r • unitPhase θ) (Complex.I * (r • unitPhase θ)) = (angleField I f θ t : E) := by
  let d := fun s : ℝ => r • unitPhase s
  have hd : HasDerivAt d (Complex.I * (r • unitPhase θ)) θ := by
    rw [mul_smul_comm]
    exact (unitPhase_derivative θ).const_smul r
  have hh : a ∘ d = (fun α => f α t) := funext he
  have h := curve_complex_derivative (I := I) ha hd
  rw [hh] at h
  exact h.symm

end

end AncientKRF.TwoPlanes
end
