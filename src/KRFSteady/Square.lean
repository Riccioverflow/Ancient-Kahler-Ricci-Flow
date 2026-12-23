import KRFSteady.Pairing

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
omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem directional_sq (hk : IsKahler g J) (u : M → ℝ) (x : M) (z : TangentSpace I x) :
    (mvfderiv (I := I) u x z)^2 ≤ g.inner x (gradientFun g u x) (gradientFun g u x) *
      g.inner x z z := by
  rw [← inner_gradientFun g]
  exact (euclidean hk x).cauchy _ _

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem square (S : SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ,ℝ) ∞ u) (hx : u x = 0) (a : ℝ) :
    ScalarJet S t x (fun _ y => a * (u y)^2)
      (-(2 * a * (S.metric t).inner x
      (gradientFun (S.metric t) u x) (gradientFun (S.metric t) u x))) := by
  let g := S.metric t
  have r := regular_of_smooth g x hu
  have e : ScalarJet S t x (fun _ y => u y * u y)
      (-(2 * g.inner x (gradientFun g u x) (gradientFun g u x))) := by
    refine ⟨r.mul r,differentiableAt_const _ |>.hasDerivAt,?_⟩
    change deriv (fun _ : ℝ => u x * u x) t -
      laplacian (metricCov g) g (fun y => u y * u y) x = _
    rw [deriv_const, laplacian_mul_at (metricCov g) g r.first r.first r.grad r.grad,hx]
    ring
  have h := e.weight (fun _ => a) (hasDerivAt_const t a)
  simpa only [sq,zero_mul,zero_add,mul_neg,← mul_assoc,mul_comm a (2:ℝ),g] using h

omit [I.Boundaryless] in
theorem heat_zero (S : SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M)
    (hz : ∀ t x, least S t x = 0) : heat S t x (least S) = 0 := by
  have e : least S = fun _ _ => 0 := funext fun r => funext (hz r)
  rw [e]
  exact (Rigidity.constant S t x 0).eqn.2

end Harnack.Steady
end AncientKRF
