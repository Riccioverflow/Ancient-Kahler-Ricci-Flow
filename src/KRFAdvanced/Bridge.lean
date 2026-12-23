import KRFExperiment.Sequence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.JointRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs

/-!
# Restricting the rescaled metrics to a common interval

The analytical regularity fields of the library's solution predicate are
derived from joint smoothness and the Ricci flow equation.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations

universe u
namespace AncientKRF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ A : ℝ}

def interval (ha : 0 < A) : RealTimeInterval :=
  RealTimeInterval.openInterval (-A) A 0 ⟨neg_neg_of_pos ha, ha⟩

namespace Blowups

theorem on_window (ha : 0 < A) (i : ℕ) {s : ℝ} (hs : s ∈ (interval ha).carrier) :
    |s| ≤ A + (i : ℝ) :=
  (abs_lt.mpr (show -A < s ∧ s < A from hs)).le.trans (le_add_of_nonneg_right (by positivity))

theorem solution (B : Blowups F J κ A) (ha : 0 < A) (i : ℕ) :
    DifferentialGeometry.RicciFlow.IsSolutionOn (B.term i) (interval ha) := by
  have hs : JointSmooth (B.term i) (interval ha).carrier :=
    (B.window i).smooth.restrict (fun _ ht => abs_le.mp (on_window ha i ht))
  apply DifferentialGeometry.RicciFlow.isSolutionOn_of_joint_metric
    (interval ha) (uniqueDiffOn_Ioo (-A) A) (B.term i).metric hs
  intro t ht x v w
  rw [← DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor]
  exact ((B.window i).equation t (on_window ha i ht) x v w).hasDerivWithinAt

variable [T2Space (TangentBundle I M)]

def pointed (B : Blowups F J κ A) (ha : 0 < A) : PointedFlowSeq.{u} (I := I) where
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

theorem complete (B : Blowups F J κ A) (ha : 0 < A) :
    FlowMetricComplete (B.pointed ha) where
  complete_on i t ht := ((B.window i).complete t (on_window ha i ht)).complete

theorem bounded (B : Blowups F J κ A) (ha : 0 < A) :
    FlowCurvatureBoundedOnCompactWindows (B.pointed ha) where
  bound_on_window a b sub := by
    let C := 4 * (Module.finrank ℝ E : ℝ)^2
    refine ⟨C ^ 2, sq_nonneg _, ?_⟩
    intro i t ht x
    have h : |t| ≤ A := (abs_lt.mpr (show -A < t ∧ t < A from sub ht)).le
    have aux (y : M) : FiberMetric.normSq0S ((B.term i).metric t) y 4
        (metricRm04At ((B.term i).metric t) y) ≤ C ^ 2 := by
      have bound := B.curvature i t h y
      have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) bound 2
      rw [Real.sq_sqrt (FiberMetric.normSq0S_nonneg ((B.term i).metric t) y 4
        (metricRm04At ((B.term i).metric t) y))] at hs
      exact hs
    exact aux x

end Blowups
end AncientKRF
end
