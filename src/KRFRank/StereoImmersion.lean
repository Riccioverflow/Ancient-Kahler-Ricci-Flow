import KRFRank.SphereCoordinates
import KRFRank.PolarDifferential

/-! # Complex immersion away from a pole and the stereographic transition -/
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


theorem RoundFan.stereographic (h : RoundFan g J k p f) (ha : ContMDiff I₂ I ∞ a)
    (he : ∀ α s, 0 < s → a (s • unitPhase α) = f α (sphereRadius k s)) (hz : z ≠ 0) :
    (∀ w : ℂ, A z (Complex.I * w) = complexAxis J (a z) (A z w)) ∧ Function.Injective (A z) := by
  suffices aux : ∀ (θ r : ℝ), 0 < r →
      (∀ w : ℂ, A (r • unitPhase θ) (Complex.I * w) =
        complexAxis J (a (r • unitPhase θ)) (A (r • unitPhase θ) w)) ∧
          Function.Injective (A (r • unitPhase θ)) by
    have hp := aux z.arg ‖z‖ (norm_pos_iff.mpr hz)
    rw [unitPhase_arg hz] at hp
    exact hp
  intro θ r hr
  have hk := h.maximum.positive
  have hv := stereo_ray_derivative ha (h.ray θ) (he θ) hr
  have hw := stereo_circle_derivative (f := f) (t := sphereRadius k r) ha
    (fun α => he α r hr) θ
  let D : ℂ →L[ℝ] E := A (r • unitPhase θ)
  let w : E := speed (f θ) (sphereRadius k r)
  let y := f θ (sphereRadius k r)
  have hD : D (r • unitPhase θ) = (r * sphereSlope k r) • w := hv
  have hD' : D (Complex.I * (r • unitPhase θ)) =
      (r * sphereSlope k r) • complexAxis J y w := by
    refine Eq.trans hw ?_
    rw [h.angular θ (sphereRadius_pos hk hr).le,sineScale,sphereRadius_sine hk]
    rfl
  refine complex_direction D (complexAxis J (a (r • unitPhase θ)))
    (fun v => h.maximum.kahler.square _ v)
    (z := r • unitPhase θ) ?_ ?_
  · rw [hD]
    have hne : (show E from speed (f θ) (sphereRadius k r)) ≠ 0 :=
      (h.max_line θ (sphereRadius k r)).nonzero
    exact smul_ne_zero (mul_pos hr (sphereSlope_pos hk r)).ne' hne
  rw [hD',hD,he θ r hr,map_smul]

theorem RoundFan.transition [T2Space (TangentBundle I M)]
    (h : RoundFan g J k p f) (he : CompleteExp g P)
    (ha : ∀ α s, 0 < s → a (s • unitPhase α) = f α (sphereRadius k s)) (hz : z ≠ 0) :
    sphereChart P J k (f 0 T) (-(speed (f 0) T : E)) z = a (4/z) := by
  let d := sphereChart P J k (f 0 T) (-(speed (f 0) T : E))
  have hpolar (θ r : ℝ) (hr : 0 < r) : d (r • unitPhase θ) = a (4 / (r • unitPhase θ)) := by
    unfold d
    rw [sphereChart_polar P J k _ _ θ hr,h.returning he,unitPhase_reciprocal hr,
      ha (-θ) (4/r) (by positivity),sphereRadius_reciprocal hr]
  have eq := hpolar z.arg ‖z‖ (norm_pos_iff.mpr hz)
  rw [unitPhase_arg hz] at eq
  exact eq

end AncientKRF.TwoPlanes
end
