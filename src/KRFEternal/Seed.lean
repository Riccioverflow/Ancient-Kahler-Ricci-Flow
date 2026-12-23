/-
Adapted from DifferentialGeometry v1.0.0, Geometry/Flow/RicciFlow/Compactness/
Limits/Hamilton.lean
Copyright 2026 The DifferentialGeometry contributors. Apache-2.0.
Modified for AncientKRF to retain the initial metric, the comparison maps
and the exact extraction, or to separate the time-zero construction.
See DifferentialGeometry-LICENSE and DifferentialGeometry-NOTICE.
-/

import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.BoundedGeometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.CanonicalCompatibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.InjectivityRadius

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed




set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits


open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]

theorem canonicalSeed
    {α b : Real} (h0 : (0 : Real) ∈ Set.Ioo α b)
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D =
      DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.openInterval
        α b 0 h0)
    (hcomplete : FlowMetricComplete (I := I) X)
    (hcurv : FlowCurvatureBoundedOnCompactWindows (I := I) X)
    (hinj : FlowScaleInjectivityBound (I := I) X)
    (hconn : ∀ k : Nat,
      letI : TopologicalSpace (X.term k).M := (X.term k).topology
      ConnectedSpace (X.term k).M) :
    ∃ c : CanonicalMetricCompactness (I := I) X.atZero,
      letI : TopologicalSpace c.compactness.limit.M := c.compactness.limit.topology
      ConnectedSpace c.compactness.limit.M := by
  have hzero : (0 : Real) ∈ X.D.carrier := by
    rw [hD]
    exact h0
  have hcomplete0 : SeqMetricComplete (I := I) (X.atZero (I := I)) :=
    hcomplete.at_time hzero
  let hgeom0 : Bounds.SeqBoundedGeometry (I := I) (X.atZero (I := I)) :=
    FlowCurvatureBoundedOnCompactWindows.atZeroGeomOpen (I := I) h0 X hD hcomplete hcurv
  have hconn0 : ∀ k : Nat,
      letI : TopologicalSpace ((X.atZero (I := I)).obj k).M :=
        ((X.atZero (I := I)).obj k).topology
      ConnectedSpace ((X.atZero (I := I)).obj k).M := by
    intro k
    change @ConnectedSpace (X.term k).M (X.term k).topology
    exact hconn k
  let seed : Compactness.CheegerGromov.Gluing.MetricCompactness.MetricCompactSeed (I := I) (X.atZero (I := I)) :=
    metricCompactSeedOfBoundedGeometry (I := I) (X.atZero (I := I))
      hcomplete0 hgeom0 hinj hconn0
  have hd : Nonempty (Compactness.CheegerGromov.BoundedGeometry.NormalChart.BoundedGeometryNormalChartData (I := I) (X.atZero (I := I)) seed.decay) :=
    Compactness.CheegerGromov.BoundedGeometry.NormalChart.nonempty_bounded_geometry_normal_chart_data (I := I) (X.atZero (I := I))
      hcomplete0 hconn0 hgeom0 seed.decay seed.realizes
  let canon : CanonicalMetricCompactness (I := I) (X.atZero (I := I)) :=
    seed.higherRegularityCanonicalMetricCompactness (Classical.choice hd) hcomplete0 hconn0
  exact ⟨canon, seed.higher_regularity_canonical_metric_compactness_connected
    (Classical.choice hd) hcomplete0 hconn0⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
