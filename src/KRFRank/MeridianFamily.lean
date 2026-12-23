import KRFRank.TerminalTurn
import KRFRank.SphereExponential

/-! # Rotating a maximal holomorphic tangent direction and taking its exponential -/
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



variable {P : M → E → M}

def complexAxis (J : TangentJ I M) (p : M) : E →ₗ[ℝ] E := J p

def phaseVector (J : TangentJ I M) (p : M) (u : E) (θ : ℝ) : E :=
  Real.cos θ • u + Real.sin θ • complexAxis J p u

def meridians (P : M → E → M) (J : TangentJ I M) (p : M) (u : E) (θ t : ℝ) : M :=
  P p (t • phaseVector J p u θ)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M]
  [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem phaseVector_smooth (J : TangentJ I M) (p : M) (u : E) :
    ContDiff ℝ ∞ (phaseVector J p u) :=
  (Real.contDiff_cos.smul (contDiff_const (c := u))).add
    (Real.contDiff_sin.smul (contDiff_const (c := complexAxis J p u)))

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M]
  [CompleteSpace E] in
theorem phaseVector_derivative (hk : IsKahler g J) (p : M) (u : E) (θ : ℝ) :
    HasDerivAt (phaseVector J p u) (complexAxis J p (phaseVector J p u θ)) θ := by
  let L : E →ₗ[ℝ] E := J p
  have he : L (L u) = -u := hk.square p u
  refine (((Real.hasDerivAt_cos θ).smul_const u).add
    ((Real.hasDerivAt_sin θ).smul_const (L u))).congr_deriv ?_
  change -Real.sin θ • u + Real.cos θ • L u = L (Real.cos θ • u + Real.sin θ • L u)
  rw [map_add,map_smul,map_smul,he,smul_neg,neg_smul,add_comm]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem RoundMaximum.fan (h : RoundMaximum g J k) (he : CompleteExp g P)
    (hu : MaxLine g J u (k^2)) : RoundFan g J k x (meridians P J x u) := by
  let f := meridians P J x u
  have hf (θ : ℝ) : f θ 0 = x := by simp [f,meridians,he.center]
  have hv (θ : ℝ) : (speed (f θ) 0 : E) = phaseVector J x u θ := he.speed x _
  have hr : ContMDiff (ModelWithCorners.prod Iᵣ Iᵣ) I ∞ (Function.uncurry f) :=
    (he.regular x).comp (contMDiff_snd.smul
      ((phaseVector_smooth J x u).contMDiff.comp contMDiff_fst))
  refine ⟨⟨hr,fun θ => he.geodesic x (phaseVector J x u θ)⟩,h,hf,?_,?_⟩
  · intro θ
    let D (y : M) (a : E) := MaxLine g J (x := y) a (k^2)
    change D (f θ 0) (speed (f θ) 0)
    rw [hv,hf]
    exact hu.turn (Real.cos_sq_add_sin_sq θ)
  intro θ
  let L : M → E →ₗ[ℝ] E := fun y => J y
  change HasDerivAt (fun a => (speed (f a) 0 : E)) (L (f θ 0) (speed (f θ) 0)) θ
  rw [funext hv,hv,hf]
  exact phaseVector_derivative h.kahler x u θ


end AncientKRF.TwoPlanes
end
