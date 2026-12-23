import KRFMin.Gain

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
variable [SigmaCompactSpace M] {p : M}

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem time_zero_test (S : SolutionFamily (I := I) (M := M)) (x : M) (t : ℝ) :
    traceValue S t x 0 = deriv (fun r => S.scalar r x) t := by
  have hz : differential1FormFun (I := I) (S.scalar t) x (one 0) = 0 :=
    (differential1FormFun (I := I) (S.scalar t) x).map_coord_zero (0 : Fin 1) rfl
  rw [traceValue,hz,← inner_ricciSharp,map_zero]
  ring

theorem monotone_scalar (h : EternalKappaSolution S J κ) (hs : Sharp S h p)
    (x : M) : Monotone (fun t => S.scalar t x) := by
  apply monotone_of_deriv_nonneg
  · exact fun t => (scalar_jet h t x).eqn.1.differentiableAt
  · intro t
    rw [← time_zero_test S x t]
    exact hs.trace t x 0

theorem future_peak (h : EternalKappaSolution S J κ) (hp : ScalarPeak S p)
    (hs : Sharp S h p) (t : ℝ) (ht : 0 < t) :
    S.scalar t p = 1 ∧ traceValue S t p 0 = 0 := by
  have eq (s) (hs' : 0 < s) : S.scalar s p = 1 :=
    le_antisymm (hp.bounds s p).2 (hp.peak.symm.trans_le (monotone_scalar h hs p hs'.le))
  have e : (fun r => S.scalar r p) =ᶠ[𝓝 t] fun _ => (1:ℝ) :=
    by filter_upwards [Ioi_mem_nhds ht] with r hr using eq r hr
  rw [time_zero_test S p t,e.deriv_eq]
  exact ⟨eq t ht,deriv_const _ _⟩


end Harnack.Strong
end AncientKRF
