import KRFEternal.Diagonal
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Congruence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Locality

/-!
# A complete real solution for all time

We use equality of the metrics on open intervals, transfer every field of
the solution predicate, and then apply locality on the real line.
-/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

set_option maxHeartbeats 1600000
universe u
namespace AncientKRF
namespace Eternal
variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  (B : Blowups F J κ 1)

variable {B} (c : Seed B)

def family : SolutionFamily (I := 𝓡 n) (M := (space c).M) := ⟨metric c⟩

theorem solves_window (j : ℕ) :
    DifferentialGeometry.RicciFlow.IsSolutionOn (family c) (interval (positive j)) :=
  (row c j).sol.congr_metric (h := metric c) (fun _ ht => (metric_eq c j ht).symm)

theorem solves :
    DifferentialGeometry.RicciFlow.IsSolutionOn (family c) (RealTimeInterval.univ 0) := by
  apply DifferentialGeometry.RicciFlow.isSolutionOn_of_local_time_restrictions
  intro t _
  obtain ⟨j,hj⟩ := covers t
  exact ⟨Set.Ioo (-radius j) (radius j), isOpen_Ioo, hj, interval (positive j),
    Set.inter_subset_right, Set.inter_subset_right, solves_window c j⟩

def flow : PointedFlowData.{u} (I := 𝓡 n) (RealTimeInterval.univ 0) :=
  flowOfMetric _ (space c) (metric c) (solves c)

theorem initial : metric c 0 = (space c).metric :=
  (metric_eq c 0 ⟨neg_neg_of_pos (positive 0),positive 0⟩).trans (row c 0).zero

theorem complete (t : ℝ) : MetricComplete ((flow c).atTime t) := by
  obtain ⟨j,hj⟩ := covers t
  change MetricComplete ({space c with metric := metric c t} : PointedRiemannianManifold (I := 𝓡 n))
  rw [metric_eq c j hj]
  exact (row c j).complete t hj

theorem noncollapsed (t : ℝ) : SliceNoncollapsed (metric c t) κ := by
  obtain ⟨j,hj⟩ := covers t
  rw [metric_eq c j hj]
  exact (row c j).nc t hj

theorem normalized : Blowups.scalar (flow c) 0 (flow c).basepoint = 1 := by
  change metricScalarAt (metric c 0) (space c).basepoint = 1
  rw [metric_eq c 0 ⟨neg_neg_of_pos (positive 0),positive 0⟩]
  exact (row c 0).base

theorem scalar_bounds (t : ℝ) (x : (flow c).M) :
    Blowups.scalar (flow c) t x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨j,hj⟩ := covers t
  change metricScalarAt (metric c t) x ∈ Set.Icc (0:ℝ) 1
  rw [metric_eq c j hj]
  exact (row c j).bounds t hj x

theorem pull_converges (t : ℝ) (x : (space c).M) (v w : TangentSpace (𝓡 n) x) :
    Tendsto (fun i => pull c (diag c i) t x v w) atTop (𝓝 ((metric c t).inner x v w)) := by
  obtain ⟨j,hj⟩ := covers t
  rw [metric_eq c j hj]
  exact diag_converges c j t hj x v w

end Eternal
end AncientKRF
