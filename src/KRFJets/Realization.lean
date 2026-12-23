import KRFJets.PointValue
import KRFJets.Apply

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

namespace Harnack.Jets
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

open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent

def up (g : SmoothRiemannianMetric I M) (A : TF 1) (x : M) : TangentSpace I x :=
  cotangentSharpLinear g x (A x)

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem up_eval (g : SmoothRiemannianMetric I M) (A : TF 1) (x : M) (y : TangentSpace I x) :
    A x (one y) = g.inner x (up g A x) y := by
  rw [up,cotangentSharpLinear_apply,cotangentSharp_inner_eval]

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem up_unique (g : SmoothRiemannianMetric I M) (A : TF 1) (x : M) (w : TangentSpace I x)
    (h : ∀ y, A x (one y) = g.inner x w y) : up g A x = w := by
  apply inner_ext_at g x
  intro y
  rw [← up_eval,h]

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem up_turn (h : IsKahler g J) {A C : TF 1} (hr : Rot J A C) (x : M) :
    up g C x = J x (up g A x) := by
  apply up_unique
  intro y
  rw [hr,up_eval,kahler_skew h]

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem value_eq {D : RealTimeInterval} (hs : IsSolutionOn S D) (q : HarnackClock)
    (ht : q.time ∈ D.regular) (x : M) (A B : ℝ → TF 1) :
    value S q.origin A B q.time x =
      hamiltonHarnackQuadraticAt S q x (alt (A q.time) (B q.time) x) (A q.time x) := by
  unfold hamiltonHarnackQuadraticAt hamiltonQuadraticAt curvatureBlock
  rw [alt_tensor,← hamiltonPField_apply,← hamiltonMField_apply S hs q ht]
  rfl

theorem value_test {D : RealTimeInterval} (hs : IsSolutionOn S D) (q : HarnackClock)
    (ht : q.time ∈ D.regular) (h : IsKahler (S.metric q.time) J)
    (x : M) (A B : ℝ → TF 1) :
    value S q.origin A B q.time x =
      (blocks S q h x).test (up (S.metric q.time) (A q.time) x) (up (S.metric q.time) (B q.time) x) := by
  rw [value_eq hs q ht]
  exact point_quadratic q h _ _ _ _ _ (up_eval _ _ _) (up_eval _ _ _)

end Harnack.Jets
end AncientKRF
