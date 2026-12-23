import KRFRank.NormalSegment
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.LinearEquiv

/-! # Transporting the two endpoint subspaces to a common tangent space -/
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

namespace AncientKRF.Frankel
open Sphere.Ray
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {g : SmoothRiemannianMetric I M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative


variable {c : ℝ → M} {L : ℝ} {V : ∀ t, TangentSpace I (c t)} {J : TangentJ I M}
  {hn : IsMetricNorm (I := I) (M := M) g} {A B : Set M}
local notation "vel" => fun t : ℝ => mfderiv Iᵣ I c t (1:ℝ)

open Construction Soliton


def Closest.pmove (h : Closest g A B c L) :
    TangentSpace I (c 0) ≃ₗ[ℝ] TangentSpace I (c L) :=
  parallelTransportLinearEquivOnIcc g c (h.smooth.of_le (by decide)) h.positive

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle fun x : M => TangentSpace I x] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E fun x : M => TangentSpace I x] in
theorem Closest.field (h : Closest g A B c L) (v : TangentSpace I (c 0)) :
    ∃ V : ∀ t, TangentSpace I (c t), V 0 = v ∧ V L = h.pmove v ∧
      ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,V t⟩ : TangentBundle I M)) ∧
      (∀ t : ℝ, 0 ≤ t → covDerivAlong (I := I) g c V t = 0) ∧
      (∀ t : ℝ, 0 ≤ t → g.inner (c t) (V t) (V t) = g.inner (c 0) v v) ∧
      g.inner (c L) (V L) (vel L) = g.inner (c 0) (V 0) (vel 0) := by
  obtain ⟨V,h₀,hs,hp,hv⟩ := Sphere.Ray.parallel g h.smooth v
  have hγ : ContMDiff Iᵣ I (2:ℕ∞) c := h.smooth.of_le (by decide)
  have hf : ParallelSegment g c V L := by
    intro t ht
    exact ⟨((contMDiffAt_tangentField_iff (V := V)).mp (hs t)).2.differentiableAt
      (by simp),hp t ht.1⟩
  have ht := right_mem_Icc.mpr h.positive.le
  refine ⟨V,h₀,?_,hs,hp,hv,hf.inner (fun t _ => velocity_stationary h.smooth h.geodesic t)
    h.smooth ht⟩
  let W := parallelTransportSectionOnIcc g c hγ h.positive v
  have hw : ParallelSegment g c W L := fun t hm =>
    ⟨parallelTransportSectionOnIcc_differentiableAt g c hγ h.positive v hm,
      parallelTransportSectionOnIcc_covDerivAlong g c hγ h.positive v hm⟩
  exact parallel_transport_unique_of_eq_at_point g c le_rfl hγ V W (lo := 0) (hi := L)
    (fun t ht => (hf t ht).1) (fun t ht => (hw t ht).1)
    (fun t ht => (hf t ht).2) (fun t ht => (hw t ht).2) (left_mem_Icc.mpr h.positive.le)
    (h₀.trans (parallelTransportSectionOnIcc_initial g c hγ h.positive v).symm) L ht

theorem Closest.moved_normal (h : Closest g A B c L) (v : TangentSpace I (c 0)) :
    (AlongSet g hn A (c 0) v ∨ AlongSet g hn B (c L) (h.pmove v)) →
      g.inner (c L) (h.pmove v) (vel L) = 0 := by
  obtain ⟨V,h₀,hL,hs,_,_,he⟩ := h.field v
  have hh := h.normal (hn := hn) hs
  rw [h₀,hL] at hh he
  exact fun hh' => hh'.elim (fun ha => he.trans (hh.1 ha)) hh.2

end AncientKRF.Frankel
end
