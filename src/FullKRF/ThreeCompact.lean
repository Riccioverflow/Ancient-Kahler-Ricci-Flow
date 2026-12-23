import FullKRF.ThreeProfile
import FullKRF.EinsteinStatic
import FullKRF.ThreeNoncompact

/-! # Compact three-dimensional Type-I solutions and the full classification through dimension three -/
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
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem DimensionThree.compact_simply [SimplyConnectedSpace M] [CompactSpace M]
    (h : RealKappa F κ) (hi : F.IsTypeI) (hd : n = 3) :
    ∃ P : RealFlowCover F, P.k = n ∧ P.m = 0 := by
  obtain ⟨T,hT,hs,hm,he⟩ := profile h hi hd
  let g := scaleMetric T⁻¹ (inv_pos.mpr hT) (F.S.metric 0)
  have hc : RiemannianMetricComplete g :=
    RiemannianMetricComplete.scaleMetric (F.complete 0 le_rfl) _ (inv_pos.mpr hT)
  have hn (x : M) (v w : TangentSpace (𝓡 n) x) :
      ricciTensor g x v w = 1/2 * g.inner x v w := by
    unfold g
    rw [ricciTensor_scaleMetric,scaleMetric_inner,he,hs 0 le_rfl,sub_zero]
    ring
  obtain ⟨P⟩ := lemma_2_3_le_three (RicciShrinker.of_einstein hc hn) hd.le
  let N : RealFactor.{u} n := { X := M, g := g, symm := P.compact_factor.1, einstein := hn }
  obtain ⟨d,hd'⟩ := compact_coords (G := g) N (Diffeomorph.refl (𝓡 n) M ∞)
    (pullbackMetricCross_refl _)
  have hcov : IsCoveringMap d := (identity_cover M).comp_homeomorph d.toHomeomorph
  apply RealFlowCover.of_compact_model rfl N d.isLocalDiffeomorph hcov d.surjective hT
  intro t ht x v w
  rw [hm t ht,← hd',localPullMetric_inner,pullbackMetricCross_inner,scaleMetric_inner]
  unfold g
  rw [scaleMetric_inner]
  ring

open Factor DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Topology.Covering DifferentialGeometry.Topology.Covering.UniversalCover
variable [ConnectedSpace M]

theorem theorem_2_10_le_three [CompactSpace M] (h : RealKappa F κ) (hi : F.IsTypeI)
    (hd : n ≤ 3) : ∃ P : RealFlowCover F, P.k = n ∧ P.m = 0 := by
  by_cases hlow : n ≤ 2
  · exact theorem_2_10_le_two h hlow
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let : Inhabited M := ⟨p⟩
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := secondCountableTopology_of_sigmaCompact (𝓡 n)
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let : CompactSpace (UniversalCover M) := h.compact_cover hi
  obtain ⟨P,hk,hm⟩ := DimensionThree.compact_simply h.lifted hi.lifted (by omega)
  obtain ⟨Q,hk',hm',_⟩ := P.descend h hi
  exact ⟨Q,hk'.trans hk,hm'.trans hm⟩

theorem theorem_1_2_le_three (hp : WeakPIC2 F) (hi : F.IsTypeI) (hc : F.Noncollapsed κ)
    (hd : n ≤ 3) : Nonempty (RealFlowCover F) := by
  by_cases hM : CompactSpace M
  · exact ⟨(theorem_2_10_le_three (realKappa_of_typeI hp hi hc) hi hd).choose⟩
  let : NoncompactSpace M := not_compactSpace_iff.mp hM
  exact theorem_1_2_noncompact_le_three hp hi hc hd

end Paper
end AncientKRF
end
