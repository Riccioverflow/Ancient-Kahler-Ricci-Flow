import FullKRF.ShrinkWidth
import FullKRF.RealCoverSpace
import FullKRF.SliceRetraction
import DifferentialGeometry.Geometry.Metric.DistancePullback
import DifferentialGeometry.Geometry.Metric.Product.Completeness

/-! # Uniformly small essential slices and compactly supported deformations -/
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
namespace Soul
open private edistOf_localPullMetric_le from DifferentialGeometry.Geometry.Metric.DistancePullback
omit [SigmaCompactSpace M]

/-- The two properties of the compact slice used in the topological
argument. Compact support may depend on the particular limit. -/
structure Core (G : SmoothRiemannianMetric (𝓡 n) M) (p : M) (W : ℝ) where
  X : Type u
  [top : TopologicalSpace X]
  [simply : SimplyConnectedSpace X]
  [localPaths : LocallyPathConnectedSpace X]
  [compact : CompactSpace X]
  slice : ContinuousMap X M
  small : ∀ x, slice x ∈ riemannianClosedBallOf G p W
  essential : ¬ slice.Nullhomotopic
  move : ∀ K : Set M, IsCompact K → ∃ L : Set M, IsCompact L ∧
    ∀ (Z : Type u) [TopologicalSpace Z] [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z],
      Shrinks Z K (range slice) L

attribute [instance] Core.top Core.simply Core.localPaths Core.compact

theorem exists_core {f : C^∞⟮𝓡 n,M;ℝ⟯} (P : ShrinkCover G f) (p : M)
    {B : ℝ} (hpos : ∀ z, 0 < metricScalarAt G z) (h : ∀ z, metricScalarAt G z ≤ B) :
    Nonempty (Core G p (shrinkWidth n B)) := by
  obtain ⟨⟨a,v⟩,rfl⟩ := P.surj p
  let : LocallyPathConnectedSpace P.C.X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin P.k)) _
  let := P.finite
  have hproper := proper_of_finite_quotient P.quotient_map
  refine ⟨{ X := P.C.X
            slice := P.slice v
            small := ?_
            essential := P.essential (P.compact_pos hpos) v
            move := fun K hK => move_to_slice P.cover P.surj hproper v hK }⟩
  intro x
  have hh := edistOf_localPullMetric_le G P.projection P.localD (a,v) (x,v)
  rw [P.pull,riemannianEDistOf_prod_left] at hh
  exact hh.trans (P.diameter h a x)

end Soul

end Paper
end AncientKRF
end
