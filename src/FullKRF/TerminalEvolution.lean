import FullKRF.ParallelConnection
import FullKRF.RealFlowCover
import FullKRF.CanonicalRicci

/-! # The symmetric covering of the terminal slice models the entire ancient flow -/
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

open Symmetry
variable [ConnectedSpace M]

theorem RealKappa.affine_of_parallel (h : RealKappa F κ)
    (hz : ParallelCurvature (F.S.metric 0)) : AffineEvolution F := by
  intro t ht x v w
  refine (TwoPlanes.affine_past (r := fun s => ricciTensor (F.S.metric s) x v w)
    (f := fun s => (F.S.metric s).inner x v w) ?_ ?_ t ht).2
  · intro s hs
    simpa only [metricRicciAt_apply_eq_ricciTensor] using F.equation s hs x v w
  intro s hs
  refine (hasDerivAt_const s (ricciTensor (F.S.metric s) x v w)).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hs] with r hr
  exact ricci_eq_of_connection (connection_eq_of_parallel
    (fun _ hu => h.parallel_past hz hu.le) hr hs) x v w

/-- No choice of a different deck action or coordinates at earlier times. -/
def SymmetricCover.flow (P : SymmetricCover (F.S.metric 0)) (h : RealKappa F κ) :
    RealFlowCover F where
  toSymmetricCover := P
  finite := (P.terminal_deck_order h).1
  evolution := by
    intro t ht x v w
    rw [localPullMetric_inner,h.affine_of_parallel P.parallel t ht,← localPullMetric_inner (F.S.metric 0) P.projection P.localD,
      ← ricciTensor_localPull (F.S.metric 0) P.projection P.localD,P.pull,
      SmoothRiemannianMetric.prod_inner,ricciTensor_productMetric,euclideanMetric_ricciTensor]
    ring

theorem RealKappa.flow_iff_terminal (h : RealKappa F κ) :
    Nonempty (RealFlowCover F) ↔ Nonempty (SymmetricCover (F.S.metric 0)) :=
  ⟨fun ⟨Q⟩ => ⟨Q.toSymmetricCover⟩,fun ⟨P⟩ => ⟨P.flow h⟩⟩

end Paper
end AncientKRF
end
