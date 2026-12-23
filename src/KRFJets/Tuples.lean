import KRFJets.Constrained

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

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
theorem tup1 {x : M} (y : TangentSpace I x) : ![y] = one y := by
  funext i; fin_cases i; rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
theorem tup2 {x : M} (y z : TangentSpace I x) : ![y,z] = vec2 y z := by
  funext i; fin_cases i <;> rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
theorem tup3 {x : M} (u y z : TangentSpace I x) : ![u,y,z] = vec3 u y z := by
  funext i; fin_cases i <;> rfl

end Harnack.Jets
end AncientKRF
