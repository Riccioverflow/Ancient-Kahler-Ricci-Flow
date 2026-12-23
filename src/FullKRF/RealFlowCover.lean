import FullKRF.RealSymmetric

/-! # One finite quotient for the entire real Ricci flow -/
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

/-- The conclusion of Theorem 1.2. The metric on the compact symmetric
factor evolves by the affine Ricci flow, including the possibility of
different scales on different factors. One map works at every time. -/
structure RealFlowCover (F : AncientFlow (𝓡 n) M) extends SymmetricCover (F.S.metric 0) where
  finite : Finite (coveringDeckGroup projection)
  evolution : ∀ t ≤ (0:ℝ), ∀ x : N.X × EuclideanSpace ℝ (Fin m),
    ∀ v w : TangentSpace ((𝓡 k).prod (𝓡 m)) x,
      (localPullMetric (F.S.metric t) projection localD).inner x v w =
        N.g.inner x.1 v.1 w.1 - 2*t * ricciTensor N.g x.1 v.1 w.1 +
          (euclideanMetric (E := EuclideanSpace ℝ (Fin m))).inner x.2 v.2 w.2

namespace RealFlowCover
variable (P : RealFlowCover F)

theorem simply : SimplyConnectedSpace (P.N.X × EuclideanSpace ℝ (Fin P.m)) :=
  SimplyConnectedSpace.prod _ _

theorem free (a : coveringDeckGroup P.projection) (x : P.N.X × EuclideanSpace ℝ (Fin P.m))
    (hx : a • x = x) : a = 1 := by
  let : SimplyConnectedSpace (P.N.X × EuclideanSpace ℝ (Fin P.m)) := P.simply
  exact coveringDeckGroup_eq_one_of_apply_eq P.cover a x hx

theorem isometry (t : ℝ) (a : coveringDeckGroup P.projection) :
    pullbackMetricCross (localPullMetric (F.S.metric t) P.projection P.localD)
        (coveringDeckGroupDiffeomorph P.localD a) =
      localPullMetric (F.S.metric t) P.projection P.localD :=
  coveringDeckGroup_isometry_cross P.localD (g := F.S.metric t) rfl a _ (fun _ => rfl)

theorem quotient_map : IsQuotientCoveringMap P.projection (coveringDeckGroup P.projection) := by
  let : SimplyConnectedSpace (P.N.X × EuclideanSpace ℝ (Fin P.m)) := P.simply
  let : LocallyPathConnectedSpace P.N.X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin P.k)) _
  exact isQuotientCoveringMap_coveringDeckGroup P.cover P.surj

end RealFlowCover

omit [SigmaCompactSpace M] in
theorem GlobalSymmetry.scale (h : GlobalSymmetry G) (a : ℝ) (ha : 0 < a) :
    GlobalSymmetry (scaleMetric a ha G) := by
  intro p
  obtain ⟨e,hp,hi,hd,he⟩ := h p
  refine ⟨e,hp,hi,hd,?_⟩
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [pullbackMetricCross_inner,scaleMetric_inner,scaleMetric_inner,
    ← pullbackMetricCross_inner,he]

end Paper
end AncientKRF
end
