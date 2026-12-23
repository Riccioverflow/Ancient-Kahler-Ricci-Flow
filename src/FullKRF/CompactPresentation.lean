import FullKRF.RealModuli
import FullKRF.ShrinkFinite
import DifferentialGeometry.Geometry.Metric.RicciSoliton.ModelCover

/-! # Finite quotient from a compact symmetric Einstein universal cover -/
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
open DifferentialGeometry.Topology.Covering DifferentialGeometry.Topology.Covering.UniversalCover

variable [ConnectedSpace M] [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]
    [Inhabited M]
omit [SigmaCompactSpace M]

theorem presentation_of_compact_cover [Finite (FundamentalGroup M (default : M))]
    [CompactSpace (UniversalCover M)] (hs : GlobalSymmetry (liftedMetric G))
    (he : ∀ x (u v : TangentSpace (𝓡 n) x),
      ricciTensor (liftedMetric G) x u v = 1/2 * (liftedMetric G).inner x u v) :
    ∃ P : RealPresentation G, P.k = n := by
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let N : RealFactor.{u} n :=
    { X := UniversalCover M, g := liftedMetric G, symm := hs, einstein := he }
  let d : N.total 0 ≃ₘ⟮(𝓡 n).prod (𝓡 0),𝓡 n⟯ UniversalCover M :=
    { toFun := Prod.fst
      invFun := fun v => (v,0)
      left_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_fst
      contMDiff_invFun := contMDiff_id.prodMk contMDiff_const }
  let p : N.total 0 → M := proj ∘ d
  have hc : IsCoveringMap p := proj_isCoveringMap.comp_homeomorph d.toHomeomorph
  have hu : Function.Surjective p :=
    DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected.comp d.surjective
  have hd : IsLocalDiffeomorph ((𝓡 n).prod (𝓡 0)) (𝓡 n) ∞ p :=
    isLocalDiffeomorph_comp (proj_localDiffeo (I := 𝓡 n)) d.isLocalDiffeomorph
  have hp : localPullMetric G p hd = N.bar 0 := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner,RealFactor.bar,SmoothRiemannianMetric.prod_inner,
      show v.2 = 0 from Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
      map_zero,zero_apply,add_zero]
    have hd' : mfderiv ((𝓡 n).prod (𝓡 0)) (𝓡 n) p x =
        ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin 0)) := by
      unfold p
      rw [mfderiv_comp x ((proj_contMDiff (I := 𝓡 n)).mdifferentiableAt (by simp))
        (d.contMDiff.mdifferentiableAt (by simp)),(proj_hasMFDerivAt_id (I := 𝓡 n) (d x)).mfderiv]
      change mfderiv ((𝓡 n).prod (𝓡 0)) (𝓡 n) (@Prod.fst N.X (EuclideanSpace ℝ (Fin 0))) x = _
      rw [mfderiv_fst]
      rfl
    rw [hd']
    rfl
  let : SimplyConnectedSpace (N.total 0) := SimplyConnectedSpace.prod _ _
  let : LocallyPathConnectedSpace N.X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) _
  let e := DifferentialGeometry.Topology.Covering.IsCoveringMap.deckMulEquivFundamentalGroup
    hc hu (default : M)
  exact ⟨⟨n,0,rfl,N,p,hd,hu,hc,hp,Finite.of_equiv _ e.symm.toEquiv⟩,rfl⟩

end Paper
end AncientKRF
end
