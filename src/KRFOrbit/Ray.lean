import KRFOrbit.Plane
import KRFOrbit.Action

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Orbit
open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open Harnack Harnack.Steady Harnack.Minimum
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
  {p : M} {X : SmoothField I M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Geodesic.Equation

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
omit [CompleteSpace E] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup TensorField.tangentSpaceNormedSpace in
theorem axis (hg : RiemannianMetricComplete g) (hc : Complete X) (hk : KillingField g X)
    (hp : X p = 0) (v : TangentSpace I p) (T : ℝ)
    (hr : (mfderiv I I (act hc T) p v : E) = (v:E)) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ,ℝ) I ∞ γ ∧ IsGeodesic g γ ∧
      γ 0 = p ∧ (mfderiv 𝓘(ℝ,ℝ) I γ 0 1 : E) = (v:E) ∧
      ∀ t, act hc T (γ t) = γ t := by
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := hg.complete
  let hE : IsMetricNorm (I := I) g := fun x w =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g x w
  refine ⟨intrinsicGeodesic g hE p v,intrinsicGeodesic_contMDiff g hE p v,
    intrinsicGeodesic_isGeodesic g hE p v, intrinsicGeodesic_zero g hE p v,
    intrinsicGeodesic_mfderiv_zero g hE p v,fun t => ?_⟩
  let w : E := t • v
  have e : (mfderiv I I (act hc T) p (t • v) : E) = w := by
    rw [map_smul]
    exact congrArg (fun y : E => t • y) hr
  have eq := expMapIntrinsic_isometry g hE (act hc T) (isometric hc hk T) p (t • v)
  rw [← intrinsicGeodesic_smul g hE p v t]
  refine eq.trans ?_
  let A (x : M) (z : E) := expMapIntrinsic g hE x z
  exact congrArg₂ A (fixed hc hp T) e

end Orbit
end AncientKRF
