import KRFRadial.Obstruction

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

namespace Radial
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
open Orbit
variable [SigmaCompactSpace M] {h : EternalKappaSolution S J κ}

/-- A large chart with a small scalar bound is incompatible with the actual
periodic trajectories. The next step is to produce this chart by noncollapse. -/
theorem chart_failure (d : Harnack.Steady.Reduction S h p)
    (peak : ScalarPeak S p) (q : Loops d) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ K : Set M, IsCompact K →
      ∃ x ∉ K, ∀ F : E → M, Chart (S.metric 0) F R →
        F '' Metric.ball 0 R = riemannianBallOf (S.metric 0) x R →
        ∃ y ∈ riemannianBallOf (S.metric 0) x R, δ < S.scalar 0 y := by
  obtain ⟨T,ht,l⟩ := q.periodic
  let R := T + 1
  let δ : ℝ := min (1/2) ((1/4) / (2*R^2+4))
  have de : δ * (2*R^2+4) ≤ 1/4 :=
    (le_div_iff₀ (by positivity : 0 < 2*R^2+4)).mp (min_le_right _ _)
  refine ⟨R,by unfold R; positivity,δ,by unfold δ; positivity,fun K hk => ?_⟩
  obtain ⟨γ,hg,hX,hk',hr,hb⟩ := l K hk
  refine ⟨γ 0,hk',fun F hc hf => ?_⟩
  by_contra! hn
  refine obstruction d peak hc hg hX ht hr ?_ (min_le_left _ _) de ?_
  · intro t hmem
    rw [hf]
    exact (hb _ hmem).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mpr
      (show T < R from lt_add_one T))
  intro z hz
  apply hn
  rw [← hf]
  exact mem_image_of_mem F hz

end Radial
end AncientKRF
