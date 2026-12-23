import KRFRadius.Normal
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
open DifferentialGeometry.Geometry.Comparison.Volume.Bishop
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF
namespace Radius
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {κ D s K : ℝ}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup TensorField.tangentSpaceNormedSpace
attribute [local instance] measurableE borelE
local notation "N" => Module.finrank ℝ E
variable [CompleteSpace E] [ConnectedSpace M] [T2Space (TangentBundle I M)]

set_option maxHeartbeats 800000 in
theorem chart (hg : RiemannianMetricComplete g) (hj : IsKahler g J) (hb : ∀ y, BKAt g J y)
    (hn : SliceNoncollapsed g κ) (x : M) (hd : 0 < D) (hs : D < s)
    (ratio : Ratio E D κ s) (hk : 0 < K)
    (hpi : 8*s ≤ Real.pi / Real.sqrt K) (he : Small N s K)
    (hR : ∀ y ∈ riemannianBallOf g x (8*s),
      metricScalarAt g y ≤ min (1/s^2) (K/(2*(N:ℝ)^2+1))) :
    ∃ F : E → M, Radial.Chart g F D ∧ F '' Metric.ball 0 D = riemannianBallOf g x D := by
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
  refine normal g hE x hd hs ratio hk hpi he ?_ (fun y v => by simpa only [metricRicciAt_apply_eq_ricciTensor] using ricci_nonneg hj y (hb y) v) ?_
  · intro y hy
    have sub := pointwise_pinching hj y (hb y)
    have small := (le_min_iff.mp (hR y hy)).2
    have tot := (le_div_iff₀ (by positivity : 0 < 2*(N:ℝ)^2+1)).mp small
    linarith [sub.1, sub.2]
  refine hn.2 x s (hd.trans hs) ?_
  intro y hy
  exact (le_min_iff.mp (hR y (lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal (by linarith))))).1

end Radius
end AncientKRF
