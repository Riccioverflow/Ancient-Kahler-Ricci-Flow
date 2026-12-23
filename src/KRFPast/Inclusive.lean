import KRFReduction.Lift
import KRFExperiment.Volume

/-! # Closed terminal time and the universal cover in Theorem 3.3 -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Analysis.TimeInterval
namespace AncientKRF
set_option maxHeartbeats 1400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ : ℝ}

/-- Use the entire half-line, keeping the one-sided derivative at time zero. -/
theorem AncientFlow.onPast (F : AncientFlow I M) :
    RicciFlow.IsSolutionOn F.S (RealTimeInterval.infiniteClosed 0 0 le_rfl) := by
  apply RicciFlow.isSolutionOn_of_joint_metric (RealTimeInterval.infiniteClosed 0 0 le_rfl)
    (uniqueDiffOn_Iic 0) F.S.metric F.smooth
  intro t ht x u v
  rw [← DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor]
  exact F.equation t (le_of_lt (show t < 0 from ht)) x u v

/-- The scalar test on arbitrarily large balls rules out a compact flat
slice at any time, even if the flow has no positive Ricci lower bound. -/
theorem AncientFlow.KappaSolution.compact_positive [CompactSpace M] [Nonempty M]
    (h : F.KappaSolution J κ) (hn : 0 < Module.finrank ℝ E) {t : ℝ} (ht : t ≤ 0) :
    ∃ p : M, 0 < F.S.scalar t p ∧ metricRm04At (F.S.metric t) p ≠ 0 := by
  obtain ⟨p,hp⟩ := (h.nc t ht).exists_positive hn
  exact ⟨p,hp,fun hz => hp.ne' (metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _ hz)⟩

variable [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]
  [ConnectedSpace M] [SecondCountableTopology M]

/-- One fixed lifted solution on all times up to and including zero. -/
def AncientFlow.lifted (F : AncientFlow I M) : AncientFlow I (UniversalCover M) where
  S := F.S.universalCover
  complete t ht := F.S.universalCover_complete t (F.complete t ht)
  smooth := by
    apply metricCLMSection_jointContMDiffOn_of_chartGram_on F.S.universalCover.metric (Iic 0)
    apply chartGramMatrix_joint_contMDiffOn_of_pullback F.S.metric (Iic 0) F.smooth
      F.S.universalCover.metric proj (proj_contMDiff (I := I))
    intro t _ x v w
    rw [(proj_hasMFDerivAt_id (I := I) x).mfderiv]
    rfl
  equation t ht x v w := by
    have h := F.equation t ht (proj x) v w
    have he : ricciTensor (F.S.universalCover.metric t) x v w =
        ricciTensor (F.S.metric t) (proj x) v w :=
      ricciTensor_lifted_natural (F.S.metric t) x v w
        (Connection.chartRiemannBasisIdentity_LeviCivita (liftedMetric (F.S.metric t)) x)
        (Connection.chartRiemannBasisIdentity_LeviCivita (F.S.metric t) (proj x))
    have a := metricRicciAt_apply_eq_ricciTensor (I := I) (F.S.metric t) (proj x) v w
    have b := metricRicciAt_apply_eq_ricciTensor (I := I) (F.S.universalCover.metric t) x v w
    have e := b.trans (he.trans a.symm)
    rw [e]
    exact h

theorem AncientFlow.KappaSolution.lifted (h : F.KappaSolution J κ) :
    F.lifted.KappaSolution (coverJ J) κ := by
  obtain ⟨B,hB,hb⟩ := h.bounded
  refine ⟨fun t ht => (h.kahler t ht).universalCover,
    fun t ht x => (h.bk t ht (proj x)).universalCover, ⟨B,hB,?_⟩,
    fun t ht => (h.nc t ht).universalCover⟩
  intro t ht x
  exact (cover_rmNorm (F.S.metric t) x).trans_le (hb t ht (proj x))

theorem AncientFlow.IsTypeI.lifted (h : F.IsTypeI) : F.lifted.IsTypeI := by
  obtain ⟨C,hC,b⟩ := h
  exact ⟨C,hC,fun t ht x => (cover_rmNorm (F.S.metric t) x).trans_le (b t ht (proj x))⟩

end AncientKRF
