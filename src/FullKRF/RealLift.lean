import FullKRF.RealPull
import FullKRF.RealSymmetric
import KRFPast.Inclusive
import KRFRank.Theorem33
import DifferentialGeometry.Geometry.Curvature.UniversalCover

/-! # Lifting the real κ-solution and descending the curvature decay estimate -/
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

open Factor DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Topology.Covering DifferentialGeometry.Topology.Covering.UniversalCover
variable [ConnectedSpace M] [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]
  [Inhabited M] [SecondCountableTopology M]

theorem RealKappa.lifted (h : RealKappa F κ) : RealKappa F.lifted κ := by
  obtain ⟨B,hB,hb⟩ := h.bounded
  refine ⟨?_,⟨B,hB,?_⟩,fun t ht => (h.nc t ht).universalCover⟩
  · intro t ht y
    change PIC2 (paperRm (liftedMetric (F.S.metric t)) y)
    rw [universalCover_liftedMetric_eq_localPull]
    exact PIC2.local_pull proj (proj_localDiffeo (I := 𝓡 n)) y (h.pic t ht _)
  intro t ht x
  exact (cover_rmNorm (F.S.metric t) x).trans_le (hb t ht (proj x))

theorem typeI_iff_lift : F.IsTypeI ↔ F.lifted.IsTypeI := by
  refine ⟨fun h => h.lifted,?_⟩
  rintro ⟨C,hC,b⟩
  refine ⟨C,hC,?_⟩
  intro t ht x
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨y,rfl⟩ := DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected x
  exact (cover_rmNorm (F.S.metric t) y).symm.trans_le (b t ht y)

theorem RealKappa.typeI_of_kahler_lift (h : RealKappa F κ)
    {A : TangentJ (𝓡 n) (UniversalCover M)} (hj : F.lifted.Kahler A) :
    F.IsTypeI := by
  have hk : F.lifted.KappaSolution A κ :=
    ⟨hj,h.lifted.pic.bk A,h.lifted.bounded,h.lifted.nc⟩
  exact typeI_iff_lift.mpr hk.typeI

end Paper
end AncientKRF
end
