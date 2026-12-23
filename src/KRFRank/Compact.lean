import KRFRank.Result
import KRFRank.NoPlane
import KRFCover.Simply

/-! # Positive Ricci curvature of every compact κ-solution, including time zero -/
noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

theorem AncientFlow.positive_of_compact_simply_connected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [SimplyConnectedSpace M] [CompactSpace M]
    {F : AncientFlow 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}
    (hk : F.Kahler J) (hb : F.HasBK J) (t : ℝ) (ht : t ≤ 0)
    (x : M) (v : TangentSpace 𝓘(ℝ,E) x) (hv : v ≠ 0) :
    0 < ricciTensor (F.S.metric t) x v v := by
  obtain ⟨hr,hp⟩ := AncientFlow.past_rank hk hb
  have hs := sub_lt_self t zero_lt_one
  have hl := hs.trans_le ht
  have hn := (hp _ hl).compact_rank (hk _ hl.le) (hb _ hl.le) (F.complete _ hl.le) x
  exact ((hk t ht).rank_positive_iff x (hb t ht x)).mp (hn.trans (hr hs.le ht x x)) v hv

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [CompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

theorem AncientFlow.KappaSolution.compact_ricci_positive (h : F.KappaSolution J κ)
    (t : ℝ) (ht : t ≤ 0) (x : M) (v : TangentSpace (𝓡 n) x) (hv : v ≠ 0) :
    0 < ricciTensor (F.S.metric t) x v v := by
  let : Inhabited M := ⟨x⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := Comparison.Volume.secondCountableTopology_of_sigmaCompact (𝓡 n)
  let : CompactSpace (UniversalCover M) := Cover.compact_cover h
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have hproj : Function.Surjective (proj : UniversalCover M → M) :=
    DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected
  obtain ⟨y,hy⟩ := hproj x
  let u : TangentSpace (𝓡 n) y := v
  have hp := AncientFlow.positive_of_compact_simply_connected
    h.lifted.kahler h.lifted.bk t ht y u hv
  have he := ricciTensor_lifted_natural (F.S.metric t) y u u
    (Connection.chartRiemannBasisIdentity_LeviCivita (liftedMetric (F.S.metric t)) y)
    (Connection.chartRiemannBasisIdentity_LeviCivita (F.S.metric t) (proj y))
  let q (p : M) : ℝ := ricciTensor (F.S.metric t) p v v
  have hh : 0 < q (proj y) := hp.trans_eq he
  rw [hy] at hh
  exact hh

theorem AncientFlow.KappaSolution.simply_of_compact_operator [NeZero n]
    (h : F.KappaSolution J κ) (ho : Cover.NonnegativeOperator (F.S.metric 0)) :
    SimplyConnectedSpace M :=
  Cover.simply_of_positive h (Cover.positive_holomorphic (h.kahler 0 le_rfl) ho
    (h.compact_ricci_positive 0 le_rfl))

end AncientKRF
end
