import KRFSphere.Coray
import KRFSphere.Constant
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.Completeness

/-! # The null ray forced by a compact complex curve, in intrinsic notation -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Topology Manifold ContDiff NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Exponential.Intrinsic
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Sphere.Ray
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Dolbeault
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace D Y] [CompactSpace Y]
  {U : TangentJ 𝓘(ℝ,D) Y}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "I₁" => 𝓘(ℝ,E)


variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [SigmaCompactSpace M] [T2Space M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}

theorem real_of_sphere_at (hc : RiemannianMetricComplete g)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) (hn : ¬ CompactSpace M)
    (C : TwoCharts U) {f : Y → M} (hf : ComplexEmbedding (D := D) J f) (y : Y) :
    RealNullRay g J (f y) := by
  let : NoncompactSpace M := not_compactSpace_iff.mp hn
  let : IsManifold I₁ 1 M := IsManifold.of_le (I := I₁) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I₁ M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle I₁ M) := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I₁ x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I₁ x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I₁ M
  let m : MetricSpace M := HopfRinow.riemMetricSpace (I := I₁) (M := M)
  let : MetricSpace M := m
  let : PseudoMetricSpace M := m.toPseudoMetricSpace
  let : PseudoEMetricSpace M := m.toPseudoEMetricSpace
  let : UniformSpace M := m.toUniformSpace
  let : IsRiemannianManifold I₁ M := ⟨fun _ _ => rfl⟩
  let : @CompleteSpace M m.toUniformSpace := hc.complete
  have hE : IsMetricNorm (I := I₁) g := fun x w =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g x w
  obtain ⟨_,ha,_⟩ := HopfRinow.exists_isometric_ray g hE (f (C.a 0))
  apply real_from_busemann_at hE hk hb ha C hf (mem_range_self _)
  rintro x ⟨w,rfl⟩
  exact (constant hE hk hb ha C hf w y).le

theorem of_sphere_at (hc : RiemannianMetricComplete g)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) (hn : ¬ CompactSpace M)
    (C : TwoCharts U) {f : Y → M} (hf : ComplexEmbedding (D := D) J f) (y : Y) :
    BisectionalNullRay g J (f y) := by
  exact (real_of_sphere_at hc hk hb hn C hf y).bisectional

theorem of_sphere (hc : RiemannianMetricComplete g)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) (hn : ¬ CompactSpace M)
    (C : TwoCharts U) {f : Y → M} (hf : ComplexEmbedding (D := D) J f) :
    ∃ x ∈ range f, BisectionalNullRay g J x := by
  exact ⟨_,mem_range_self (C.a 0),of_sphere_at hc hk hb hn C hf (C.a 0)⟩

end AncientKRF.Sphere.Ray
end
