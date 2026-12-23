import KRFInfinity.Bounds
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


namespace Infinity
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open Set Filter Harnack Harnack.Height
open scoped Topology
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
  {p : M} [SigmaCompactSpace M] [ConnectedSpace M]
  {h : EternalKappaSolution S J κ}
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations

namespace Train
variable (B : Train J κ) {A : ℝ}

omit [ConnectedSpace M] in
theorem solution (ha : 0 < A) (i : ℕ) :
    DifferentialGeometry.RicciFlow.IsSolutionOn (B.term i) (interval ha) := by
  apply DifferentialGeometry.RicciFlow.isSolutionOn_of_joint_metric (interval ha)
    (uniqueDiffOn_Ioo (-A) A) (B.term i).metric ((B.window i).smooth.restrict (subset_univ _))
  intro t _ x v w
  rw [← metricRicciAt_apply_eq_ricciTensor]
  exact ((B.window i).equation t x v w).hasDerivWithinAt

variable [T2Space (TangentBundle I M)]
def pointed (ha : 0 < A) : PointedFlowSeq (I := I) where
  D := interval ha
  term i := {
    M := M
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    sigmaCompact := inferInstance
    t2 := inferInstance
    t2TangentBundle := inferInstance
    basepoint := B.center i
    S := B.term i
    isSolution := B.solution ha i
  }

omit [ConnectedSpace M] in
theorem complete (ha : 0 < A) :
    FlowMetricComplete (B.pointed ha) where
  complete_on i t _ := ((B.window i).complete t).complete

omit [ConnectedSpace M] in
theorem bounded (ha : 0 < A) :
    FlowCurvatureBoundedOnCompactWindows (B.pointed ha) where
  bound_on_window _ _ _ := by
    let C := 2 * (Module.finrank ℝ E : ℝ)^2 * B.Q⁻¹
    refine ⟨C ^ 2, sq_nonneg _, ?_⟩
    intro i t _ x
    have aux (y : M) : FiberMetric.normSq0S ((B.term i).metric t) y 4
        (metricRm04At ((B.term i).metric t) y) ≤ C ^ 2 := by
      have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) (B.curvature i t y) 2
      rw [Real.sq_sqrt (FiberMetric.normSq0S_nonneg ((B.term i).metric t) y 4
        (metricRm04At ((B.term i).metric t) y))] at hs
      exact hs
    exact aux x

end Train

end Infinity
end AncientKRF
