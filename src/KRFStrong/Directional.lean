import KRFMin.Gain
import KRFSplitting.RankMP
import DifferentialGeometry.Geometry.Connection.TensorNabla.HomTrace
import DifferentialGeometry.Geometry.Connection.Realization.SmoothSectionsLocal
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace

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

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [CompleteSpace E] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
theorem directional (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f)
    {X : (y : M) → TangentSpace I y} (hx : ContMDiff I (I.prod 𝓘(ℝ,E)) ∞ (T% X))
    (x : M) (z : TangentSpace I x) :
    mvfderiv (I := I) (fun y => mvfderiv (I := I) f y (X y)) x z -
      mvfderiv (I := I) f x (metricCov g X x z) = hessFun g f x z (X x) := by
  have eq := (leviCivitaConnection_isMetricCompatible g).mvfderiv_inner z
    ((gradientFun_smooth g hf).mdifferentiableAt (by simp) (x := x))
    (hx.mdifferentiableAt (by simp))
  simp only [inner_gradientFun] at eq
  rw [hessFun_eq_cov_grad g hf, metricCov, eq, add_sub_cancel_right]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem scalar_lap (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (x : M) :
    (∑ i, (mvfderiv (I := I) (fun y =>
        mvfderiv (I := I) f y (smoothOrthoFrame g x i y)) x (smoothOrthoFrame g x i x) -
      mvfderiv (I := I) f x
        (metricCov g (smoothOrthoFrame g x i) x (smoothOrthoFrame g x i x)))) =
    laplacian (metricCov g) g f x := by
  let e := smoothOrthoFrameBasis g x
  have he (i j) : g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    simp only [e,smoothOrthoFrameBasis_apply]
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  rw [metricCov,laplacian_eq_sum_hessFun g f hf x e he]
  apply Finset.sum_congr rfl
  intro i _
  simp only [e,smoothOrthoFrameBasis_apply]
  exact directional g hf (smoothOrthoFrame_smooth g x i) x _


end Harnack.Strong
end AncientKRF
