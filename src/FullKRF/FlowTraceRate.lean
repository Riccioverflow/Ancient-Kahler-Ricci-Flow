import FullKRF.JetDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.VolumeVariation

/-! # Variation of the volume density on a noncompact Ricci flow -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic (towerReactionSum)
namespace AncientKRF
namespace Paper
namespace Frequency

set_option maxHeartbeats 1850000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable [IsManifold I ∞ M]
variable [T2Space M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}


open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Analysis.Integration.Measure.Family
open DifferentialGeometry.Geometry.Metric.Volume

/-- Local part of DG's compact_ricciFlow_volumeVariation_on_regular,
separated from the integration step to allow compact support on an open manifold. -/
theorem trace_identity (S : SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {t : ℝ} (ht : t ∈ D.regular) (z : M) :
    traceTimeDerivMetric (I := I) S.metric t z = -2 * S.scalar t z := by
  have hEq : Metric.Family.MetricVariationEquationDerivAt (I := I) (Metric.Family.flowG (I := I) (M := M) S)
      (RicciAtFamily.toTensorField (I := I) S.ricciAt) t := by
    intro x X Y
    simpa only [RicciAtFamily.toTensorField_apply, Metric.Family.flowG,
      SolutionFamily.family] using
      metricDerivAt (I := I) S hS ⟨t, ht⟩ x X Y
  have hScalar : scalarRealizesRicciTraceInFrame (I := I)
      (S.scalar t) ((RicciAtFamily.toTensorField (I := I) S.ricciAt) t)
      (volumeTraceInvMetricComponents (I := I) (M := M)
        ((Metric.Family.flowG (I := I) (M := M) S).metric t))
      (volumeTraceFrame (I := I) (M := M)) := by
    intro y
    have hy : y ∈ (trivializationAt E (TangentSpace I) y).baseSet :=
      mem_baseSet_trivializationAt E (TangentSpace I) y
    have hinv : MetricInverseInBasis (I := I) ((Metric.Family.flowG (I := I) (M := M) S).metric t) y
        (chartBasisFamily (I := I) y hy)
        (fun i j => chartInvGramMatrix (I := I) ((Metric.Family.flowG (I := I) (M := M) S).metric t)
          y y i j) :=
      chartInvGram_inverse (I := I) ((Metric.Family.flowG (I := I) (M := M) S).metric t) y hy
    have htrace := metricTracePair0SAt_eq_sum_basis (I := I)
      ((Metric.Family.flowG (I := I) (M := M) S).metric t)
      (chartBasisFamily (I := I) y hy)
      (fun i j => chartInvGramMatrix (I := I) ((Metric.Family.flowG (I := I) (M := M) S).metric t)
        y y i j)
      hinv (S.ricciAt t y)
    change S.scalar t y =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((Metric.Coordinates.chartGramMatrix (I := I) ((Metric.Family.flowG (I := I) (M := M) S).metric t) y y)⁻¹) i j *
          (S.ricciAt t y (vec2 (I := I) (chartBasisVecFiber (I := I) y i y)
            (chartBasisVecFiber (I := I) y j y)))
    rw [S.scalar_apply]
    change metricTracePair0SAt (I := I) ((Metric.Family.flowG (I := I) (M := M) S).metric t)
      (S.ricciAt t y) = _
    rw [htrace]
    simp only [chartBasisFamily_apply, chartInvGramMatrix]
  have htrace : ∀ x : M,
      traceTimeDerivMetric (I := I) (S.metric) t x = (-2 : ℝ) * S.scalar t x := by
    intro x
    have h := traceTimeDerivMetricAt_eq_neg_two_scalar (I := I) (M := M)
      (Metric.Family.flowG (I := I) (M := M) S) (RicciAtFamily.toTensorField (I := I) S.ricciAt)
      (S.scalar) (fun X Y => (hEq x X Y).deriv)
      (scalar_eq_trace
        (I := I) (M := M) (S.scalar t) ((RicciAtFamily.toTensorField (I := I) S.ricciAt) t)
        (volumeTraceInvMetricComponents (I := I) (M := M)
          ((Metric.Family.flowG (I := I) (M := M) S).metric t))
        (volumeTraceFrame (I := I) (M := M)) hScalar x)
    simpa only [traceTimeDerivMetricAt_eq, metricFamilyForMeasure,
      Metric.Family.flowG, SolutionFamily.family] using h
  exact htrace z

end Frequency

end Paper
end AncientKRF
end
