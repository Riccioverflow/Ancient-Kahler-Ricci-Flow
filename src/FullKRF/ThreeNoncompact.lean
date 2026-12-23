import FullKRF.ThreeCylinder
import FullKRF.RealSurfaceCover
import FullKRF.ProductScale

/-! # The noncompact cases of Theorems 1.2 and 2.15 in dimensions at most three -/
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
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem DimensionThree.noncompact [ConnectedSpace M] [NoncompactSpace M]
    (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F) (hd : n = 3) :
    ∃ P : RealFlowCover F, P.k = 2 ∧ P.m = 1 ∧
      (Nat.card (coveringDeckGroup P.projection) : ℝ) ≤ commonBound n κ := by
  obtain ⟨z⟩ := (inferInstance : Nonempty M)
  let : Inhabited M := ⟨z⟩
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨T,hT,a,ha⟩ := cylinder h hi hn hd
  obtain ⟨N,e,he⟩ := round_factor.{u} (k := 2) (by decide)
  let S : SymmetricFactor.{u} 2 := { X := N.X, g := N.g, symm := N.symm }
  let L : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  let d := e.prodCongrCross L.toContinuousLinearEquiv.toDiffeomorph
  let f := d.trans a
  let p : N.total 1 → M := proj ∘ f
  have hc : IsCoveringMap p := proj_isCoveringMap.comp_homeomorph f.toHomeomorph
  have hu : Function.Surjective p :=
    DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected.comp f.surjective
  have hp : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 n) ∞ p :=
    isLocalDiffeomorph_comp (proj_localDiffeo (I := 𝓡 n)) f.isLocalDiffeomorph
  apply RealFlowCover.of_scaled_product h hi (m := 1) hd.symm N hp hc hu hT
  intro t ht x v w
  have hh : localPullMetric (F.S.metric t) p hp =
      pullbackMetricCross (liftedMetric (F.S.metric t)) f :=
    descent_pull (N := S) (G := F.S.metric t) f hp
  rw [hh]
  unfold f d
  rw [← pullbackMetricCross_trans,ha t ht,pullbackMetricCross_prodCongrCross,
    linear_pull_euclidean,SmoothRiemannianMetric.prod_inner,← he,
    pullbackMetricCross_inner,pullbackMetricCross_inner,roundSphereShrinkerMetric,
    scaleMetric_inner,scaleMetric_inner,roundSphereShrinkerRadius_sq (by decide : 2 ≤ 2)]
  norm_num
  ring

theorem theorem_1_2_noncompact_le_three [ConnectedSpace M] [NoncompactSpace M]
    (hp : WeakPIC2 F) (hi : F.IsTypeI) (hc : F.Noncollapsed κ)
    (hd : n ≤ 3) : Nonempty (RealFlowCover F) := by
  have h := realKappa_of_typeI hp hi hc
  by_cases hlow : n ≤ 2
  · exact h.classify_le_two hlow
  by_cases hn : Nonflat F
  · exact ⟨(DimensionThree.noncompact h hi hn (by omega)).choose⟩
  exact ⟨(theorem_1_2_flat h.nc hn).choose⟩

theorem theorem_2_15_le_three [SimplyConnectedSpace M] [NoncompactSpace M]
    (h : RealKappa F κ) (hi : F.IsTypeI) (hd : n ≤ 3) :
    ∃ P : RealFlowCover F,
      ∃ e : (P.N.X × EuclideanSpace ℝ (Fin P.m)) ≃ₘ⟮(𝓡 P.k).prod (𝓡 P.m),𝓡 n⟯ M,
      ∀ t ≤ (0:ℝ), ∀ x v w, (pullbackMetricCross (F.S.metric t) e).inner x v w =
        P.N.g.inner x.1 v.1 w.1 - 2*t * ricciTensor P.N.g x.1 v.1 w.1 +
          (euclideanMetric (E := EuclideanSpace ℝ (Fin P.m))).inner x.2 v.2 w.2 := by
  obtain ⟨P⟩ := theorem_1_2_noncompact_le_three h.pic hi h.nc hd
  obtain ⟨e,_,he⟩ := P.trivial_cover
  exact ⟨P,e,he⟩

end Paper
end AncientKRF
end
