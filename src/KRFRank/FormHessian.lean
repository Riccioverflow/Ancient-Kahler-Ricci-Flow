import KRFRank.FormClosed
import DifferentialGeometry.Geometry.Curvature.Bochner.ContractedBianchi

/-! # Second derivatives of a closed Hermitian form -/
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



variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}

def HessianLines (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2)
    (y : M) (w a z : TangentSpace I y) : Prop :=
  let D := metricNabla0S g (metricNabla0S g B) y
  (D (vec4 w a z z) = D (vec4 w z z a) + D (vec4 w (J y z) (J y z) a)) ∧
  (D (vec4 w a z z) = D (vec4 w z a z) + D (vec4 w (J y z) a (J y z)))

omit [BoundarylessManifold I M] [CompleteSpace E] in
theorem FormClosed.along (h : FormClosed g J B) (hk : IsKahler g J)
    (hγ : ContMDiff Iᵣ I ∞ γ) (a z : TangentSpace I (γ 0)) :
    HessianLines g J B (γ 0) (mfderiv Iᵣ I γ 0 (1:ℝ)) a z := by
  obtain ⟨A,ha,hA⟩ := line_transport hk hγ a
  obtain ⟨Z,hz,hZ⟩ := line_transport hk hγ z
  obtain ⟨hz₀,hz₁,_⟩ := hZ.self_of_nhds
  have ha₀ := hA.self_of_nhds.1
  have h₁ := dform_along (B := B) hγ ha₀ hz₀ hz₀
  have h₂ := (dform_along (B := B) hγ hz₀ hz₀ ha₀).add (dform_along (B := B) hγ hz₁ hz₁ ha₀)
  have h₃ := (dform_along (B := B) hγ hz₀ ha₀ hz₀).add (dform_along (B := B) hγ hz₁ ha₀ hz₁)
  have he := h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall
    (fun t => (h (γ t) (A t) (Z t)).1)))
  have he' := h₁.unique (h₃.congr_of_eventuallyEq (Eventually.of_forall
    (fun t => (h (γ t) (A t) (Z t)).2)))
  rw [ha,hz] at he he'
  exact ⟨he,he'⟩

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [BoundarylessManifold I M] [CompleteSpace E] in
theorem FormClosed.hessian (h : FormClosed g J B) (hk : IsKahler g J)
    (hc : RiemannianMetricComplete g) (x : M) (w z : TangentSpace I x) :
    HessianLines g J B x w w z := by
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
  have hh := h.along hk (intrinsicGeodesic_contMDiff g hE x w) w z
  let Q (y : M) (v : E) := HessianLines g J B y v w z
  exact (congrArg₂ Q h₀ hv).mp hh

end AncientKRF.TwoPlanes
end
