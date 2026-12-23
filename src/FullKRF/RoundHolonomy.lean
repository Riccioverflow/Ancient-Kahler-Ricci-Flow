import FullKRF.ShrinkHolonomy
import FullKRF.RoundAlternative

/-! # Classification and round evolution under the rotation condition at one backward limit point -/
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
open Isotropic.Deform.Jacobi

theorem RealKappa.strict_of_rotations [ConnectedSpace M] [CompactSpace M] [NeZero n]
    (h : RealKappa F κ) (ht : t < 0) {x : M} (hk : RotationHolonomy (F.S.metric t) x) :
    StrictPIC2 (F.S.metric t) :=
  flow_rotations_strict h.pic ht hk (h.compact_positive _ ht _)

theorem LimitShrinker.strict_of_rotations [ConnectedSpace M] [NeZero n]
    (h : LimitShrinker G κ) {x : M} (hk : RotationHolonomy G x) : StrictPIC2 G := by
  obtain ⟨_,hs⟩ := h.potential
  exact shrinker_rotations_strict hs h.pic hk ((h.pic x).scalar_positive _ (h.nonflat x))

variable [ConnectedSpace M] [CompactSpace M]
variable [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] {B : Train F κ}

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

theorem theorem_2_10_rotation_limit (c : Seed B)
    (h : LimitShrinker ((limit c).metric (-1)) κ)
    (hd : 3 ≤ n) {x : (space c).M}
    (hk : RotationHolonomy ((limit c).metric (-1)) x) :
    (∃ P : RealFlowCover F, P.k = n ∧ P.m = 0) ∧
    ∃ (G : SmoothRiemannianMetric (𝓡 n) M) (T : ℝ) (hT : 0 < T),
      RoundModel G (1/(2*((n:ℝ)-1))) ∧ ∀ t (ht : t ≤ 0),
      F.S.metric t = scaleMetric (T-t) (sub_pos.mpr (ht.trans_lt hT)) G := by
  let : ConnectedSpace (space c).M := c.targetConn
  have hs := LimitShrinker.strict_of_rotations h hk
  exact ⟨theorem_2_10_strict_limit c h hd hs,round_profile_of_strict_limit c h hd hs⟩

theorem no_rotations_of_unclassified (c : Seed B)
    (h : LimitShrinker ((limit c).metric (-1)) κ)
    (hf : ¬ ∃ P : RealFlowCover F, P.k = n ∧ P.m = 0) (x : (space c).M) :
    ¬ RotationHolonomy ((limit c).metric (-1)) x := by
  have hd := (null_plane_of_unclassified c h hf).1
  exact fun hk => hf (theorem_2_10_rotation_limit c h (by omega) hk).1

end Paper
end AncientKRF
end
