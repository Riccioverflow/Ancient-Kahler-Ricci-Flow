import FullKRF.RealSplit
import DifferentialGeometry.Geometry.Curvature.UniversalCover

/-! # Splitting the universal covering of a weakly PIC₂ shrinker -/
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

/-- The compact factor here still has a shrinking potential. Its symmetry and
Einstein equations are separate conclusions. -/
structure ShrinkCover (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n,M;ℝ⟯) where
  k : ℕ
  m : ℕ
  dim : k + m = n
  C : CompactShrink.{u} k
  projection : C.X × EuclideanSpace ℝ (Fin m) → M
  localD : IsLocalDiffeomorph ((𝓡 k).prod (𝓡 m)) (𝓡 n) ∞ projection
  surj : Function.Surjective projection
  cover : IsCoveringMap projection
  pull : localPullMetric g projection localD = C.g.prod euclideanMetric
  finite : Finite (coveringDeckGroup projection)
  potential : ∀ z, f (projection z) = C.ψ z.1 + ‖z.2‖ ^ 2 / 4

variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

theorem RicciShrinker.cover_splitting [ConnectedSpace M] (h : RicciShrinker G f)
    (hp : ∀ x, PIC2 (paperRm G x)) : Nonempty (ShrinkCover G f) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  let : Inhabited M := ⟨x⟩
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := secondCountableTopology_of_sigmaCompact (𝓡 n)
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have hh : ∀ y, PIC2 (paperRm (liftedMetric G) y) := by
    rw [universalCover_liftedMetric_eq_localPull]
    exact fun y => PIC2.local_pull proj (proj_localDiffeo (I := 𝓡 n)) y (hp _)
  obtain ⟨S⟩ := h.lift.splitting hh
  let D := S.C.X × EuclideanSpace ℝ (Fin S.m)
  let p : D → M := proj ∘ S.iso
  have hc : IsCoveringMap p := proj_isCoveringMap.comp_homeomorph S.iso.toHomeomorph
  have hu : Function.Surjective p :=
    DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected.comp S.iso.surjective
  let I := (𝓡 S.k).prod (𝓡 S.m)
  have hd : IsLocalDiffeomorph I (𝓡 n) ∞ p :=
    isLocalDiffeomorph_comp (proj_localDiffeo (I := 𝓡 n)) S.iso.isLocalDiffeomorph
  have hm : localPullMetric G p hd = S.C.g.prod euclideanMetric := by
    refine Eq.trans ?_ ((congrArg (fun k => pullbackMetricCross k S.iso)
      (universalCover_liftedMetric_eq_localPull G)).symm.trans S.metric)
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [localPullMetric_inner,pullbackMetricCross_inner,localPullMetric_inner]
    unfold p
    rw [mfderiv_comp z ((proj_contMDiff (I := 𝓡 n)).mdifferentiableAt (by simp))
      (S.iso.contMDiff.mdifferentiableAt (by simp))]
    rfl
  let : SimplyConnectedSpace D := SimplyConnectedSpace.prod S.C.X (EuclideanSpace ℝ (Fin S.m))
  let : LocallyPathConnectedSpace S.C.X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin S.k)) _
  let : Finite (FundamentalGroup M x) := h.finite_fundamentalGroup x
  let a := DifferentialGeometry.Topology.Covering.IsCoveringMap.deckMulEquivFundamentalGroup hc hu x
  exact ⟨⟨S.k,S.m,S.dim,S.C,p,hd,hu,hc,hm,Finite.of_equiv _ a.symm.toEquiv,S.potential⟩⟩

end Paper
end AncientKRF
end
