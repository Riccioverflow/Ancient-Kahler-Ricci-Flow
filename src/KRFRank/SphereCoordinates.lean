import KRFRank.MeridianFamily
import KRFRank.ComplexDirection
import KRFRank.PoleVector

/-! # Stereographic charts at maximal holomorphic lines -/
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


def sphereChart (P : M → E → M) (J : TangentJ I M) (k : ℝ) (p : M) (w : E) : ℂ → M :=
  P p ∘ poleVector k (complexAxis J p) w

section
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [CompleteSpace E]
  [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M]

theorem sphereChart_polar (P : M → E → M) (J : TangentJ I M) (k : ℝ) (p : M) (w : E)
    (θ : ℝ) (hr : 0 < r) :
    sphereChart P J k p w (r • unitPhase θ) = meridians P J p w θ (sphereRadius k r) := by
  rw [sphereChart,Function.comp_apply,poleVector_polar k _ _ hr]
  rfl

end

section
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] [I.Boundaryless]

theorem CompleteExp.sphereChart_regular (he : CompleteExp g P) (J : TangentJ I M)
    (k : ℝ) (p : M) (w : E) :
    ContMDiff I₂ I ∞ (sphereChart P J k p w) :=
  (he.regular p).comp (poleVector_smooth k (complexAxis J p) w).contMDiff

theorem CompleteExp.sphereChart_derivative (he : CompleteExp g P) (J : TangentJ I M)
    (k : ℝ) (p : M) (w : E) (v : ℂ) :
    (mfderiv I₂ I (sphereChart P J k p w) 0 v : E) =
      (1/k) • (v.re • w + v.im • complexAxis J p w) := by
  let d := poleVector k (complexAxis J p) w
  have hd : MDifferentiableAt I₂ 𝓘(ℝ,E) d 0 :=
    ((poleVector_smooth k (complexAxis J p) w).differentiable (by decide) 0).mdifferentiableAt
  have hh := mfderiv_comp_apply 0 ((he.regular p).mdifferentiable (by decide) (d 0)) hd v
  have hz : d 0 = (0 : E) := poleVector_zero _ _ _
  let F := fun s : E => (mfderiv 𝓘(ℝ,E) I (P p) s : E →L[ℝ] E)
  have h0 : F (d 0) = ContinuousLinearMap.id ℝ E := by rw [hz]; exact he.differential p
  refine Eq.trans hh ?_
  change F (d 0) (mfderiv I₂ 𝓘(ℝ,E) d 0 v) = _
  rw [h0,mfderiv_eq_fderiv]
  exact poleVector_derivative k (complexAxis J p) w v

end

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [I.Boundaryless] in
theorem MaxLine.nonzero (hu : MaxLine g J u c) : (u : E) ≠ 0 := by
  intro he
  have he' : u = 0 := he
  have h := hu.unit
  simp [he'] at h

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [I.Boundaryless] in
theorem MaxLine.at_origin (hu : MaxLine g J u (k^2)) (hk : 0 < k)
    (he : CompleteExp g P) :
    let d := sphereChart P J k x u
    let D : ℂ →L[ℝ] E := mfderiv I₂ I d 0
    (∀ w : ℂ, D (Complex.I * w) = complexAxis J (d 0) (D w)) ∧ Function.Injective D := by
  let d := sphereChart P J k x u
  let D : ℂ →L[ℝ] E := mfderiv I₂ I d 0
  have hD : ∀ v : ℂ, D v = (1/k) • (v.re • (show E from u) + v.im • complexAxis J x u) :=
    he.sphereChart_derivative J k x u
  have h0 : d 0 = x := by simp [d,sphereChart,he.center]
  refine complex_direction D (complexAxis J (d 0)) (fun w => hu.kahler.square _ w)
    (z := 1) ?_ ?_
  · simp only [hD,Complex.one_re,Complex.one_im,one_smul,zero_smul,add_zero]
    exact smul_ne_zero (one_div_ne_zero hk.ne') (show (show E from u) ≠ 0 from hu.nonzero)
  simp [hD,h0]

end AncientKRF.TwoPlanes
end
