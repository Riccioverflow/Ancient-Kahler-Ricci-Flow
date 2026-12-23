import KRFOrbit.Circle
import DifferentialGeometry.Geometry.Metric.CurveSpeed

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

namespace Orbit
open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open Harnack Harnack.Steady Harnack.Minimum
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
  {p : M} {X : SmoothField I M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
omit [BoundarylessManifold I M] [CompleteSpace E] in
theorem speed (hc : Complete X) (x : M) :
    ContMDiff 𝓘(ℝ,ℝ) I ∞ (curveAt X hc x) ∧
    ∀ t, mfderiv 𝓘(ℝ,ℝ) I (curveAt X hc x) t 1 = X (curveAt X hc x t) := by
  refine ⟨(contMDiff_curveAt X X.contMDiff hc).comp (f := fun t => (t,x))
    (contMDiff_id.prodMk contMDiff_const),fun t => ?_⟩
  rw [(curveAt_integralCurve X hc x t).mfderiv]
  exact one_smul ℝ _

omit [BoundarylessManifold I M] [CompleteSpace E] in
theorem distance (hc : Complete X) (hs : ∀ x, g.inner x (X x) (X x) ≤ 1)
    (x : M) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannianEDistOf g x (curveAt X hc x t) ≤ ENNReal.ofReal T := by
  have q := speed hc x
  have e := riemannianEDistOf_le_of_curve_speed_bound g ht.1
    (q.1.contMDiffOn.of_le (by simp)) (C := 1) (by
      intro r _
      rw [q.2]
      exact Real.sqrt_le_one.mpr (hs _))
  rw [curveAt_zero X hc x,sub_zero,ENNReal.ofReal_one,one_mul] at e
  exact e.trans (ENNReal.ofReal_le_ofReal ht.2)

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
  [T2Space (TangentBundle I M)] [ConnectedSpace M]

omit [CompleteSpace E] [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
theorem complete (hg : RiemannianMetricComplete g) (p : M)
    (hs : ∀ x, g.inner x (X x) (X x) ≤ 1) : Complete X := by
  apply exists_globalIntegralCurve_of_linearGrowth g hg X X.contMDiff p zero_le_one
  intro x
  rw [one_mul]
  exact (Real.sqrt_le_one.mpr (hs x)).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)

end Orbit
end AncientKRF
