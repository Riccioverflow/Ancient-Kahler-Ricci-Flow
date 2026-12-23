import KRFAncient.Trace
import KRFDescent.Positive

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

namespace Harnack.Ancient
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
  [NeZero (Module.finrank ℝ E)] {p : M}

theorem at_peak (h : EternalKappaSolution S J κ) (hp : ScalarPeak S p) :
    traceValue S 0 p 0 = 0 ∧
    ∀ w, (unshifted (S.metric 0) (h.kahler 0) p).pair (J p) w 0 = 0 := by
  have hz : differential1FormFun (I := I) (S.scalar 0) p (one 0) = 0 :=
    (differential1FormFun (I := I) (S.scalar 0) p).map_coord_zero (0 : Fin 1) rfl
  have ht : traceValue S 0 p 0 = 0 := by
    rw [traceValue,hp.critical.deriv,hz,← inner_ricciSharp,map_zero]
    ring
  exact ⟨ht,(equality h hp 0 p 0).2.mp ht⟩

/-- The paired and scalar inequalities globally, with their common equality at the peak. -/
structure Sharp (S : SolutionFamily (I := I) (M := M)) (h : EternalKappaSolution S J κ)
    (p : M) : Prop where
  pair : ∀ t x w v, 0 ≤ (unshifted (S.metric t) (h.kahler t) x).pair (J x) w v
  trace : ∀ t x v, 0 ≤ traceValue S t x v
  zero : ∀ t x v, traceValue S t x v = 0 ↔
    ∀ w, (unshifted (S.metric t) (h.kahler t) x).pair (J x) w v = 0
  peak : traceValue S 0 p 0 = 0
  null : ∀ w, (unshifted (S.metric 0) (h.kahler 0) p).pair (J p) w 0 = 0

theorem sharp (h : EternalKappaSolution S J κ) (hp : ScalarPeak S p) :
    Sharp S h p :=
  ⟨paired_nonneg h hp,fun t x v => (equality h hp t x v).1,
   fun t x v => (equality h hp t x v).2,(at_peak h hp).1,(at_peak h hp).2⟩

end Harnack.Ancient
end AncientKRF
