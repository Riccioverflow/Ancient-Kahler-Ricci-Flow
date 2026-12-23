import KRFSteady.Potential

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
variable [SigmaCompactSpace M] [SimplyConnectedSpace M] [T2Space (TangentBundle I M)]
  [NeZero (Module.finrank ℝ E)] {p : M}

theorem potential (hp : Positive S) (h : EternalKappaSolution S J κ) (peak : ScalarPeak S p)
    (t : ℝ) :
    ∃ f : C^∞⟮I, M; ℝ⟯, gradientRicciSoliton (S.metric t) f 0 ∧
      gradFun (S.metric t) f = vector S t := by
  obtain ⟨f,hd⟩ := primitive (S.metric t) (field hp h t) (cov hp h peak t)
  have hv : gradFun (S.metric t) f = vector S t := by
    funext x
    apply inner_ext_at (S.metric t) x
    intro v
    rw [inner_gradFun]
    exact hd x v
  refine ⟨f,?_,hv⟩
  intro x u v
  rw [hessFun_eq_cov_grad _ f.contMDiff]
  change ricciTensor (S.metric t) x u v +
    (S.metric t).inner x (metricCov (S.metric t) (gradFun (S.metric t) f) x u) v = _
  rw [hv,cov hp h peak,map_neg,neg_apply,inner_ricciSharp]
  ring

omit [T2Space (TangentBundle I M)] [CompleteSpace E] [SigmaCompactSpace M]
  [SimplyConnectedSpace M] [NeZero (Module.finrank ℝ E)] in
theorem hess_eq {f : C^∞⟮I, M; ℝ⟯} (hf : gradientRicciSoliton g f 0)
    (x : M) (v w : TangentSpace I x) :
    hessFun g f x v w = -ricciTensor g x v w := by
  have h := hf x v w
  linarith

end Harnack.Steady
end AncientKRF
