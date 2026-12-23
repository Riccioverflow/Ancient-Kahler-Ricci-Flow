import FullKRF.RealShrinkCover

/-! # Finite free isometric action on the compact shrinking factor times Euclidean space -/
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
namespace ShrinkCover
omit [SigmaCompactSpace M] [T2Space M]
variable {f : C^∞⟮𝓡 n,M;ℝ⟯} (P : ShrinkCover G f)

theorem simply : SimplyConnectedSpace (P.C.X × EuclideanSpace ℝ (Fin P.m)) :=
  SimplyConnectedSpace.prod _ _

theorem free (a : coveringDeckGroup P.projection) (x : P.C.X × EuclideanSpace ℝ (Fin P.m)) (hx : a • x = x) :
    a = 1 := by
  let : SimplyConnectedSpace (P.C.X × EuclideanSpace ℝ (Fin P.m)) := P.simply
  exact coveringDeckGroup_eq_one_of_apply_eq P.cover a x hx

theorem isometry (a : coveringDeckGroup P.projection) :
    pullbackMetricCross (P.C.g.prod (euclideanMetric (E := EuclideanSpace ℝ (Fin P.m)))) (coveringDeckGroupDiffeomorph P.localD a) =
      P.C.g.prod (euclideanMetric (E := EuclideanSpace ℝ (Fin P.m))) :=
  coveringDeckGroup_isometry_cross P.localD P.pull a _ (fun _ => rfl)

theorem quotient_map : IsQuotientCoveringMap P.projection (coveringDeckGroup P.projection) := by
  let : SimplyConnectedSpace (P.C.X × EuclideanSpace ℝ (Fin P.m)) := P.simply
  let : LocallyPathConnectedSpace P.C.X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin P.k)) _
  exact isQuotientCoveringMap_coveringDeckGroup P.cover P.surj

def deckEquiv (p : M) : coveringDeckGroup P.projection ≃* FundamentalGroup M p := by
  let : SimplyConnectedSpace (P.C.X × EuclideanSpace ℝ (Fin P.m)) := P.simply
  let : LocallyPathConnectedSpace P.C.X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin P.k)) _
  exact DifferentialGeometry.Topology.Covering.IsCoveringMap.deckMulEquivFundamentalGroup
    P.cover P.surj p

theorem k_lt (hn : ¬ CompactSpace M) : P.k < n := by
  have hm : P.m ≠ 0 := by
    intro hm
    let : CompactSpace (EuclideanSpace ℝ (Fin P.m)) := by
      rw [hm]
      infer_instance
    have h := isCompact_range P.cover.continuous
    rw [P.surj.range_eq] at h
    exact hn (isCompact_univ_iff.mp h)
  have hd := P.dim
  omega

def toPresentation (hs : GlobalSymmetry P.C.g)
    (he : ∀ x (v w : TangentSpace (𝓡 P.k) x),
      ricciTensor P.C.g x v w = 1/2 * P.C.g.inner x v w) : RealPresentation G :=
  ⟨P.k,P.m,P.dim,{X := P.C.X,g := P.C.g,symm := hs,einstein := he},
    P.projection,P.localD,P.surj,P.cover,P.pull,P.finite⟩

end ShrinkCover

end Paper
end AncientKRF
end
