import KRFDrop.Null

/-! # The null direction survives on the universal cover. -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Analysis.TimeInterval
namespace AncientKRF
set_option maxHeartbeats 1400000

universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]

section
variable [NeZero (Module.finrank ℝ E)] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {S : SolutionFamily (I := I) (M := M)} {J : TangentJ I M} {κ : ℝ}

theorem EternalKappaSolution.cover_with_null (h : EternalKappaSolution S J κ)
    {p : M} (hp : ScalarPeak S p)
    (hn : ∃ v : TangentSpace I p, v ≠ 0 ∧ ricciTensor (S.metric 0) p v v = 0) :
    ∃ P : PeakFlow.{u} I κ, ¬ PositiveRicci P := by
  let _ : Inhabited M := ⟨p⟩
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let _ : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := I)
  let _ : SecondCountableTopology M := secondCountableTopology_of_sigmaCompact I
  let q : UniversalCover M := basePoint
  have hq : ScalarPeak S.universalCover q := ScalarPeak.universalCover (q := q) hp
  have hs := h.universalCover
  let P : PeakFlow.{u} I κ := {
    M := UniversalCover M
    noncompact := hs.noncompact hq
    p := q
    S := S.universalCover
    J := coverJ J
    solution := hs
    peak := hq }
  refine ⟨P,fun hpos => ?_⟩
  obtain ⟨v,hv,he⟩ := hn
  have hi : 0 < ricciTensor (liftedMetric (S.metric 0)) q v v := hpos 0 q v hv
  have eq : ricciTensor (liftedMetric (S.metric 0)) q v v = ricciTensor (S.metric 0) p v v :=
    ricciTensor_lifted_natural (S.metric 0) q v v
      (Connection.chartRiemannBasisIdentity_LeviCivita (liftedMetric (S.metric 0)) q)
      (Connection.chartRiemannBasisIdentity_LeviCivita (S.metric 0) (proj q))
  exact hi.ne' (eq.trans he)

end
end AncientKRF
