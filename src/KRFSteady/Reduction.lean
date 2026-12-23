import KRFSteady.Normalize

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

namespace Harnack.Steady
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
open CovariantDerivative Realization
open scoped RealInnerProductSpace
open RankMP
open Minimum Ancient Strong
variable [SigmaCompactSpace M]

/-- All spatial assertions in the steady reduction use the same minimizer.
The potential is produced separately on each time slice. -/
structure Reduction (S : SolutionFamily (I := I) (M := M)) (h : EternalKappaSolution S J κ)
    (p : M) : Prop extends Equality S h p where
  pos : Positive S
  gradient : ∀ t, ∃ f : C^∞⟮I, M; ℝ⟯, gradientRicciSoliton (S.metric t) f 0 ∧
    gradFun (S.metric t) f = vector S t
  spatial : ∀ t x (u : TangentSpace I x),
    metricCov (S.metric t) (vector S t) x u = -ricciSharp (S.metric t) x u
  holomorphic : ∀ t x (u : TangentSpace I x),
    metricCov (S.metric t) (vector S t) x (J x u) =
      J x (metricCov (S.metric t) (vector S t) x u)
  killing : ∀ t, KillingField (S.metric t) ((h.kahler t).rotate (field pos h t))
  normalized : ∀ t, 0 ≤ t → ∀ x,
    S.scalar t x + (S.metric t).inner x (vector S t x) (vector S t x) = 1

theorem reduce [SimplyConnectedSpace M] [T2Space (TangentBundle I M)]
    [NeZero (Module.finrank ℝ E)] {p : M}
    (h : EternalKappaSolution S J κ) (peak : ScalarPeak S p) (hp : Positive S) :
    Reduction S h p := by
  refine ⟨equality_all h peak hp, hp, potential hp h peak, cov hp h peak, ?_,
    fun t => rotated (h.kahler t) (field hp h t) (cov hp h peak t),hamilton hp h peak⟩
  intro t x u
  rw [cov hp h peak,cov hp h peak,commute (h.kahler t),map_neg]

end Harnack.Steady
end AncientKRF
