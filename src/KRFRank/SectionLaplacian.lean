import KRFRank.SectionHessian
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness

/-! # Joint Laplacian comparison for the scalar barrier and curvature -/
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

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [BoundarylessManifold I M] in
theorem value_hessian_bound (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    {f : M → ℝ} (hf : ContMDiff I Iᵣ ∞ f)
    {c : ℝ} (hw : weight g x u v = 1)
    (hm : testValue g J x u v = c - f x)
    (hb : ∀ᶠ y in 𝓝 x, ∀ z w, testValue g J y z w ≤ (c-f y) * weight g y z w ^ 2)
    (w : TangentSpace I x) :
    lineHessian g J x u u w + lineHessian g J x v v w - 2 * lineHessian g J x u v w +
      hessFun g f x w w ≤ 0 := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hc.complete
  have hE : IsMetricNorm (I := I) g := fun z r =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g z r
  let γ := intrinsicGeodesic g hE x w
  have h₀ : γ 0 = x := intrinsicGeodesic_zero g hE x w
  have hv : (mfderiv Iᵣ I γ 0 (1:ℝ) : E) = w := intrinsicGeodesic_mfderiv_zero g hE x w
  have h1 : weight g (γ 0) u v = 1 := by
    exact (congrArg (fun p : M => weight g p u v) h₀).trans hw
  have h2 : testValue g J (γ 0) u v = c - f (γ 0) :=
    (congrArg (fun p : M => testValue g J p u v) h₀).trans
      (hm.trans (congrArg (fun p => c - f p) h₀.symm))
  have h3 : ∀ᶠ y in 𝓝 (γ 0), ∀ z w, testValue g J y z w ≤ (c-f y) * weight g y z w ^ 2 :=
    by rwa [h₀]
  have h := value_geodesic hk (intrinsicGeodesic_contMDiff g hE x w)
    (intrinsicGeodesic_isGeodesic g hE x w) hf u v h1 h2 h3
  let Q (p : M) (z : E) := lineHessian g J p u u z + lineHessian g J p v v z -
    2 * lineHessian g J p u v z + hessFun g f p z z
  exact (congrArg₂ Q h₀ hv).symm.trans_le h

omit [BoundarylessManifold I M] in
theorem value_lap_bound (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    {f : M → ℝ} (hf : ContMDiff I Iᵣ ∞ f)
    {c : ℝ} (hw : weight g x u v = 1)
    (hm : testValue g J x u v = c - f x)
    (hb : ∀ᶠ y in 𝓝 x, ∀ z w, testValue g J y z w ≤ (c-f y) * weight g y z w ^ 2) :
    onPair J x u v (roughLap0SField g (metricRm04 g) x) +
      laplacian (leviCivitaConnection g) g f x ≤ 0 := by
  unfold onPair roughLap0SField covDiv0SField
  rw [laplacian_eq_sum_hessFun g f hf x _ (frame g x),
    metricTraceFirstTwoField_apply_orthonormal_basis g _ (frame g x),
    metricTraceFirstTwoField_apply_orthonormal_basis g _ (frame g x),
    metricTraceFirstTwoField_apply_orthonormal_basis g _ (frame g x),
    ← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_nonpos fun _ _ => value_hessian_bound hk hc hf hw hm hb _

end AncientKRF.TwoPlanes
end
