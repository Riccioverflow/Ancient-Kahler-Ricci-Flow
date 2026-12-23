import FullKRF.SpreadMetric
import KRFRank.PastBall

/-! # Volume loss over a parabolic time at the scale of a tested ball -/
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
  {g : SmoothRiemannianMetric I M}

namespace ScalarSpread
open RealPropagation
open Propagation
open Harnack hiding clock penalty
open Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 1100000
variable [SigmaCompactSpace M] {F : AncientFlow I M} {K a b L B T : ℝ}

variable {q w P Z A c : ℝ} {N : ℕ}

open Factor DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)]

theorem balls (h : Nonneg F) (hi : F.IsTypeI) :
    ∃ D > (0:ℝ), ∀ t ≤ 0, ∀ r > (0:ℝ), 1-t ≤ r^2 → ∀ p,
      (∀ x ∈ riemannianBallOf (F.S.metric t) p r, F.S.scalar t x ≤ 1/r^2) →
      vol (F.S.metric (t-r^2)) p r ≤ ENNReal.ofReal D * vol (F.S.metric t) p r := by
  obtain ⟨L,hL,hm⟩ := metric_bound h hi
  refine ⟨Real.sqrt (L^Module.finrank ℝ E),by positivity,fun t ht r hr hb p hs => ?_⟩
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  have ha : t-r^2 ≤ t := sub_le_self _ (sq_nonneg _)
  have sub : riemannianBallOf (F.S.metric (t-r^2)) p r ⊆ riemannianBallOf (F.S.metric t) p r := by
    intro y hy
    have hd := riemannianEDistOf_antitone_of_ricci_nonnegative F.S F.onPast
      (a := t-r^2) (b := t) (fun _ hs => hs.2.trans ht) (fun _ hs => hs.2.trans_le ht)
      (by
        intro u hu z v
        rw [← metricRicciAt_apply_eq_ricciTensor]
        exact h u (hu.2.le.trans ht) z v) p y
    exact lt_of_le_of_lt (hd ⟨le_rfl,ha⟩ ⟨ha,le_rfl⟩ ha) hy
  refine (MeasureTheory.measure_mono (μ := riemannianVolumeMeasure I M
    (F.S.metric (t-r^2))) sub).trans ?_
  exact riemannianVolumeMeasure_le_on _ _ (Metric.isOpen_riemannianBallOf _ _ _).measurableSet
    hL (fun x hx => hm t ht r hr hb x (hs x hx))

end ScalarSpread
end AncientKRF
end
