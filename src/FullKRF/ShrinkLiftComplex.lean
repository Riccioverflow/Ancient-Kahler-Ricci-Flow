import FullKRF.ShrinkKahler
import FullKRF.ShrinkRotation
import FullKRF.RealDescent
import KRFReduction.Cover

/-! # Lemma 2.3 for a Kähler universal cover, including the potential on every quotient -/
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
variable [ConnectedSpace M] {f : C^∞⟮𝓡 n,M;ℝ⟯}

theorem lemma_2_3_kahler_lift [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]
    [Inhabited M] [SecondCountableTopology M]
    (h : RicciShrinker G f) (hp : ∀ x, PIC2 (paperRm G x))
    {K : TangentJ (𝓡 n) (UniversalCover M)} (hk : IsKahler (liftedMetric G) K) :
    ∃ Q : RealPresentation G, Centered Q f := by
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have hh : ∀ y, PIC2 (paperRm (liftedMetric G) y) := by
    rw [universalCover_liftedMetric_eq_localPull]
    exact fun y => PIC2.local_pull proj (proj_localDiffeo (I := 𝓡 n)) y (hp _)
  obtain ⟨S⟩ := h.lift.splitting hh
  obtain ⟨A,ha⟩ := S.kahler hk
  let N : SymmetricFactor.{u} S.k :=
    {X := S.C.X, g := S.C.g, symm := S.C.symmetric_kahler ha}
  let D := S.C.X × EuclideanSpace ℝ (Fin S.m)
  let p : D → M := proj ∘ S.iso
  have hc : IsCoveringMap p := proj_isCoveringMap.comp_homeomorph S.iso.toHomeomorph
  have hu : Function.Surjective p :=
    DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected.comp S.iso.surjective
  let I := (𝓡 S.k).prod (𝓡 S.m)
  have hd : IsLocalDiffeomorph I (𝓡 n) ∞ p :=
    isLocalDiffeomorph_comp (proj_localDiffeo (I := 𝓡 n)) S.iso.isLocalDiffeomorph
  have hm : localPullMetric G p hd = S.C.g.prod euclideanMetric :=
    (descent_pull (N := N) (G := G) S.iso hd).trans S.metric
  let P : SymmetricCover G := ⟨S.k,S.m,S.dim,N,p,hd,hu,hc,hm⟩
  exact (h.centered_iff_parallel hp).mpr P.parallel

theorem lemma_2_3_kahler (h : RicciShrinker G f) (hp : ∀ x, PIC2 (paperRm G x))
    (hk : IsKahler G J) : ∃ Q : RealPresentation G, Centered Q f := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  let : Inhabited M := ⟨x⟩
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := secondCountableTopology_of_sigmaCompact (𝓡 n)
  exact lemma_2_3_kahler_lift h hp hk.universalCover

end Paper
end AncientKRF
end
