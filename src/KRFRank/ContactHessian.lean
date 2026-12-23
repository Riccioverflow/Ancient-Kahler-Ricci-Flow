import KRFRank.ContactAlong
import KRFRank.VerticalContact

/-! # Tracing the horizontal second derivative at a perturbed maximum -/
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

open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {C b t r ε K : ℝ}

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [BoundarylessManifold I M] in
theorem TestContact.hessian (h : TestContact g J B u ε K b)
    (hk : IsKahler g J) (hc : RiemannianMetricComplete g) (w : TangentSpace I x) :
    ε*slope K b (formAt B x u u) * (
      metricNabla0S g (metricNabla0S g B) x (metricTraceInput (I := I) w w (vec2 u u)) +
        K * (metricNabla0S g B x (vec3 w u u))^2) ≤
      lineHessian g J x u u w := by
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
  have ht : TestContact g J B (x := γ 0) u ε K b :=
    (congrArg (fun p : M => TestContact g J B (x := p) u ε K b) h₀).mpr h
  have he := ht.along (intrinsicGeodesic_contMDiff g hE x w)
    (intrinsicGeodesic_isGeodesic g hE x w) hk
  let P (y : M) (z : E) := ε*slope K b (formAt B y u u) * (
    metricNabla0S g (metricNabla0S g B) y (metricTraceInput (I := I) z z (vec2 u u)) +
      K * (metricNabla0S g B y (vec3 z u u))^2)
  let Q (y : M) (z : E) := lineHessian g J y u u z
  exact (congrArg₂ P h₀ hv).symm.trans_le (he.trans_eq (congrArg₂ Q h₀ hv))

omit [BoundarylessManifold I M] in
theorem TestContact.trace (h : TestContact g J B u ε K b)
    (hk : IsKahler g J) (hc : RiemannianMetricComplete g) (hK : 0 ≤ K)
    (hw : g.inner x v v = 1) :
    ε*slope K b (formAt B x u u) * (
      roughLap0SField g B x (vec2 u u) + K * (metricNabla0S g B x (vec3 v u u))^2) ≤
    roughLap0SField g (metricRm04 g) x (vec4 u (J x u) u (J x u)) := by
  obtain ⟨f,i,hf,hi⟩ := through_unit hw
  unfold roughLap0SField covDiv0SField
  rw [metricTraceFirstTwoField_apply_orthonormal_basis g _ hf,
    metricTraceFirstTwoField_apply_orthonormal_basis g _ hf]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h.hessian hk hc (f j))
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at he
  refine le_trans ?_ he
  apply mul_le_mul_of_nonneg_left _ (mul_pos h.pos h.slope_pos).le
  apply add_le_add le_rfl
  rw [← hi]
  exact Finset.single_le_sum (fun j _ => mul_nonneg hK (sq_nonneg _)) (Finset.mem_univ i)


end AncientKRF.TwoPlanes
end
