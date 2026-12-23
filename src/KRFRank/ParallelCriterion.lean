import KRFRank.ModelCurvature

/-! # A parallel curvature criterion on the original ancient solution -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply


open Symmetry
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Operator


theorem AncientFlow.parallel_lifted
    [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]
    [SecondCountableTopology M] (F : AncientFlow (𝓡 n) M) {t : ℝ}
    (hp : ParallelCurvature (F.S.metric t)) :
    ParallelCurvature (F.lifted.S.metric t) := by
  rw [parallel_iff] at hp ⊢
  intro x
  change curvDerivNorm 1 (liftedMetric (F.S.metric t)) x = 0
  rw [universalCover_liftedMetric_eq_localPull,curvDerivNorm_localPullMetric,hp]

theorem Product.RicciFactor.compact_of_parallel {d : ℕ} (B : RicciFactor.{u} d κ)
    (hd : 2 ≤ d) {t : ℝ} (ht : t ≤ 0) (hp : ParallelCurvature (B.flow.S.metric t)) :
    CompactSpace B.N := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty B.N)
  exact hp.radial.compact (B.flow.complete t ht) hd p (B.positive t ht p)

theorem Product.RicciFactor.symmetric_iff_parallel {d : ℕ} (B : RicciFactor.{u} d κ)
    (hd : 2 ≤ d) :
    CompactHermitianSymmetric B.flow B.complex ↔
      ∀ t ≤ 0, ∃ a ≤ t, ParallelCurvature (B.flow.S.metric a) := by
  let : NeZero d := ⟨by omega⟩
  refine ⟨fun hs t ht => ⟨t,le_rfl,nabla_zero hs t ht⟩,fun hp => ?_⟩
  obtain ⟨a,ha,hg⟩ := hp 0 le_rfl
  let : CompactSpace B.N := B.compact_of_parallel hd ha hg
  exact compact_of_nabla_zero B.solution hp

/-- One slice of parallel curvature suffices for the compact factor and
the descent, without any symmetry assumption in advance. -/
theorem AncientFlow.KappaSolution.compact_model_of_parallel (h : F.KappaSolution J κ)
    {t : ℝ} (ht : t ≤ 0) (hp : ParallelCurvature (F.S.metric t)) (p : M) :
    Backward.CompactModel F J κ (ricciRank (F.S.metric t) p) := by
  by_cases hr : ricciRank (F.S.metric t) p < 6
  · exact h.compact_model_of_rank_lt_six ht hr
  let : Inhabited M := ⟨p⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := Comparison.Volume.secondCountableTopology_of_sigmaCompact (𝓡 n)
  obtain ⟨d,k,c,B,he,_,hc,hr',hm⟩ := h.cover_model
  rw [hr' _ ht] at hr ⊢
  let : CompactSpace B.N := B.compact_of_parallel (by omega) ht
    ((hm.parallel_iff_factor ht).mp (F.parallel_lifted hp))
  obtain ⟨hsc,hdesc⟩ := h.descend_compact_factor B hm
  exact ⟨hsc,k,c,B,he,hc,inferInstance,hdesc⟩

/-- No factorization, compactness, lower Ricci bound or choice of a limit
is assumed in this criterion. The vanishing condition is on M itself. -/
theorem AncientFlow.KappaSolution.classification_iff_parallel_past (h : F.KappaSolution J κ) :
    Classification F J ↔
      ∀ t ≤ 0, ∃ a ≤ t, ParallelCurvature (F.S.metric a) := by
  refine ⟨fun hc t ht => ⟨t,le_rfl,hc.parallel ht⟩,fun hp => ?_⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨a,ha,hg⟩ := hp 0 le_rfl
  by_cases hr : ricciRank (F.S.metric a) p < 4
  · exact h.theorem_3_3_of_rank_lt_four ha hr
  obtain ⟨hsc,k,c,B,he,_,_,hm⟩ := h.compact_model_of_parallel ha hg p
  refine Or.inr ⟨hsc,_,k,c,B,by omega,he,
    (B.symmetric_iff_parallel (by omega)).mpr ?_,hm⟩
  intro t ht
  obtain ⟨b,hb,hb'⟩ := hp t ht
  exact ⟨b,hb,(hm.parallel_iff_factor (hb.trans ht)).mp hb'⟩

theorem AncientFlow.KappaSolution.classification_iff_parallel (h : F.KappaSolution J κ) :
    Classification F J ↔ ∀ t ≤ 0, ParallelCurvature (F.S.metric t) :=
  ⟨fun hc _ ht => hc.parallel ht,fun hp =>
    h.classification_iff_parallel_past.mpr fun t ht => ⟨t,le_rfl,hp t ht⟩⟩

end AncientKRF
end
