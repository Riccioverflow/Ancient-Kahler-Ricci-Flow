import KRFReduction.Cover

/-!
# The normalized eternal flow on the universal cover

The curvature sign, completeness, bounds, marked maximum and the
scalar-ball volume condition all refer to one lifted family.
-/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {S : SolutionFamily (I := I) (M := M)} {J : TangentJ I M} {κ : ℝ}

theorem EternalKappaSolution.solution (h : EternalKappaSolution S J κ) :
    RicciFlow.IsSolutionOn S (RealTimeInterval.univ 0) := by
  apply RicciFlow.isSolutionOn_of_joint_metric (RealTimeInterval.univ 0)
    uniqueDiffOn_univ S.metric h.smooth
  intro t _ x u v
  rw [← DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor]
  exact (h.equation t x u v).hasDerivWithinAt

theorem EternalKappaSolution.noncompact [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
    (h : EternalKappaSolution S J κ) {p : M} (hp : ScalarPeak S p) :
    ¬ CompactSpace M :=
  Reduction.not_compact_of_scalar h.solution (fun x => (hp.bounds 0 x).1)
    (zero_lt_one.trans_eq hp.peak.symm)

variable [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]
  [ConnectedSpace M] [SecondCountableTopology M]

theorem EternalKappaSolution.universalCover (h : EternalKappaSolution S J κ) :
    EternalKappaSolution S.universalCover (coverJ J) κ := by
  have hs := RicciFlow.IsSolutionOn.universalCover S h.solution
  obtain ⟨B,hB,hb⟩ := h.bounded
  refine ⟨fun t => S.universalCover_complete t (h.complete t), ?_, ?_,
    fun t => (h.kahler t).universalCover, fun t x => (h.bk t (proj x)).universalCover,
    ⟨B,hB,?_⟩,fun t => (h.nc t).universalCover⟩
  · exact hs.smoothMetric.metricCLMSection_contMDiffOn (Set.Subset.refl _)
  · intro t x u v
    exact hasDerivWithinAt_univ.mp (hs.equation ⟨t,Set.mem_univ _⟩ x u v)
  · intro t x
    exact (cover_rmNorm (S.metric t) x).trans_le (hb t (proj x))

omit [SigmaCompactSpace M] [ConnectedSpace M] [SecondCountableTopology M] in
theorem ScalarPeak.universalCover {q : UniversalCover M} (hp : ScalarPeak S (proj q)) :
    ScalarPeak S.universalCover q := by
  have hm : S.universalCover.scalar 0 q = 1 := (S.universalCover_scalar 0 q).trans hp.peak
  refine ⟨hm,?_,?_,?_⟩
  · intro t x
    rw [S.universalCover_scalar]
    exact hp.bounds t (proj x)
  · have he : (fun t => S.universalCover.scalar t q) = (fun t => S.scalar t (proj q)) :=
      funext fun t => S.universalCover_scalar t q
    rw [he]
    exact hp.critical
  · intro hz
    have h0 := metricScalarAt_eq_zero_of_metricRm04At_eq_zero (S.universalCover.metric 0) q hz
    exact zero_ne_one (h0.symm.trans hm)

end AncientKRF
