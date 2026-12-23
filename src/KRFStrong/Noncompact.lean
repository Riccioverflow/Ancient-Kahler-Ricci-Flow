import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Trivial
import KRFStrong.Rank
import DifferentialGeometry.Geometry.Connection.LeviCivita.LeviCivitaAgreement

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

variable [SigmaCompactSpace M] [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

set_option maxHeartbeats 1100000 in
theorem propagate (h : EternalKappaSolution S J κ) {f : ℝ → M → ℝ}
    (hf : ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × M => f z.1 z.2))
    (hn : ∀ t x, 0 ≤ f t x) (hu : ∀ t x, 0 ≤ heat S t x f)
    {s t : ℝ} (hst : s ≤ t) (x y : M) (hz : f t y = 0) :
    f s x = 0 := by
  let D := CovariantDerivative.trivial I M ℝ
  have hc : D.IsMetricCompatible := CovariantDerivative.trivial_isMetricCompatible I M ℝ
  have ds : ContMDiffCovariantDerivative D ∞ := by
    unfold D
    infer_instance
  exact zero_using_bundle h D ds hc hf hn hu hst x y hz (1 : ℝ) one_ne_zero

end Harnack.Strong
end AncientKRF
