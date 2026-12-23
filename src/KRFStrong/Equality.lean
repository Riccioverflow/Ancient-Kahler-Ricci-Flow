import KRFStrong.Noncompact
import KRFStrong.Peak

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

namespace Harnack.Strong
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
open Minimum Ancient
variable [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
  [NeZero (Module.finrank ℝ E)] {p : M}

theorem everywhere (h : EternalKappaSolution S J κ) (hp : ScalarPeak S p)
    (pos : Positive S) (t : ℝ) (x : M) : least S t x = 0 := by
  have sh := sharp h hp
  let t' := max t 0 + 1
  have h0 := (future_peak h hp sh t' (by unfold t'; linarith [le_max_right t (0:ℝ)])).2
  have hn : ∀ r y, 0 ≤ least S r y := fun r y => sh.trace _ _ _
  have hz : least S t' p = 0 := le_antisymm ((pos.minimum t' p 0).1.trans_eq h0) (hn _ _)
  exact propagate h (pos.smooth h) hn (pos.super h hp)
    (show t ≤ t' by unfold t'; linarith [le_max_left t (0:ℝ)]) x p hz

structure Equality (S : SolutionFamily (I := I) (M := M)) (h : EternalKappaSolution S J κ)
    (p : M) : Prop extends Sharp S h p where
  vanishing : ∀ t x, least S t x = 0
  unique : ∀ t x v, traceValue S t x v = 0 ↔ v = vector S t x
  kernel : ∀ t x w, (unshifted (S.metric t) (h.kahler t) x).pair (J x) w (vector S t x) = 0
  time : ∀ t x, deriv (fun r => S.scalar r x) t =
    2 * ricciTensor (S.metric t) x (vector S t x) (vector S t x)
  fixed : ∀ t : ℝ, 0 ≤ t → S.scalar t p = 1 ∧ vector S t p = 0

theorem equality_all (h : EternalKappaSolution S J κ) (hp : ScalarPeak S p)
    (pos : Positive S) : Equality S h p := by
  have sh := sharp h hp
  have eq := everywhere h hp pos
  have uq (t x v) : traceValue S t x v = 0 ↔ v = vector S t x := by
    simpa only [eq] using (pos.minimum t x v).2
  refine ⟨sh,eq,uq,fun t x => (sh.zero _ _ _).mp (eq t x),?_,?_⟩
  · intro t x
    have z := eq t x
    rw [least,traceValue,pos.stationary] at z
    linarith
  · intro t ht
    rcases ht.eq_or_lt with rfl|ht
    · exact ⟨hp.peak,(pos.peak sh).2⟩
    have e := future_peak h hp sh t ht
    exact ⟨e.1,((uq t p 0).mp e.2).symm⟩

end Harnack.Strong
end AncientKRF
