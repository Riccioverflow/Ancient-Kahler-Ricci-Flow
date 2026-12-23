import FullKRF.NegativeTime
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction

/-! # Closed time slabs and spatial restriction -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions

theorem closed_slab (F : AncientFlow (𝓡 n) M) {a : ℝ} (ha : a < 0) :
    IsSolutionOn F.S (RealTimeInterval.closed a 0 ha.le) := by
  apply isSolutionOn_of_joint_metric (RealTimeInterval.closed a 0 ha.le)
    (uniqueDiffOn_Icc ha) F.S.metric (F.smooth.restrict (fun _ h => h.2))
  intro t ht x u v
  rw [← metricRicciAt_apply_eq_ricciTensor]
  exact (F.equation t ht.2.le x u v).mono (fun _ h => h.2)

theorem open_slab [NeZero n] (F : AncientFlow (𝓡 n) M) (U : TopologicalSpace.Opens M)
    {a : ℝ} (ha : a < 0) :
    IsSolutionOn ({ metric := fun t => (F.S.metric t).restrictOpen U } :
      SolutionFamily (I := 𝓡 n) (M := U)) (RealTimeInterval.closed a 0 ha.le) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : IsManifold (𝓡 n) 2 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  exact isSolutionOn_restrictOpen F.S (closed_slab F ha) U

end Paper
end AncientKRF
end
