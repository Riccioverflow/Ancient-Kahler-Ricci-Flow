import FullKRF.RoundBackward
import FullKRF.CompactPositive
import FullKRF.PicWindowPinch
import FullKRF.ParallelCover
import FullKRF.RealCoverSpace

/-! # Theorem 2.10 for a strictly PIC₂ backward limit, with no simple connectivity assumption -/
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


open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
open RealBackward DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Metric.Convergence
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
open Isotropic.Deform
variable [ConnectedSpace M] [CompactSpace M]
variable [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] {B : Train F κ}

theorem pinched_of_strict_limit (c : Seed B)
    (h : LimitShrinker ((limit c).metric (-1)) κ)
    (hd : 3 ≤ n) (hu : StrictPIC2 ((limit c).metric (-1)))
    (ht : t < 0) : Isotropic.Deform.floor (F.S.metric t) (1/n) ∧ Strict (F.S.metric t) 0 := by
  apply ancient_endpoint (fun r hr y => (B.sol.pic r hr.le y).ricci y)
    B.sol.compact_positive _ ht
  intro s hs b _
  have hg : Tendsto (fun i => B.T (index c i)) atTop atTop :=
    B.large.comp (increasing c).tendsto_atTop
  obtain ⟨i,hi,hi'⟩ := ((round_large_scales c h hd hu hs).and
    (hg.eventually (eventually_gt_atTop (-b)))).exists
  exact ⟨_,(neg_lt.mp hi').le,hi⟩

theorem parallel_of_strict_limit (c : Seed B)
    (h : LimitShrinker ((limit c).metric (-1)) κ)
    (hd : 3 ≤ n) (hu : StrictPIC2 ((limit c).metric (-1))) :
    Symmetry.ParallelCurvature (F.S.metric 0) := by
  apply parallel_endpoint
  intro t ht
  obtain ⟨hf,hi⟩ := pinched_of_strict_limit c h hd hu ht
  exact (hf.round_slice hd (F.complete t ht.le) (B.sol.compact_positive t ht) hi).1

theorem theorem_2_10_strict_limit (c : Seed B)
    (h : LimitShrinker ((limit c).metric (-1)) κ)
    (hd : 3 ≤ n) (hu : StrictPIC2 ((limit c).metric (-1))) :
    ∃ P : RealFlowCover F, P.k = n ∧ P.m = 0 := by
  obtain ⟨P⟩ := B.sol.flow_iff_parallel.mpr (parallel_of_strict_limit c h hd hu)
  have hm := P.compact_iff.mp inferInstance
  have he := P.dim
  exact ⟨P,by omega,hm⟩

end Paper
end AncientKRF
end
