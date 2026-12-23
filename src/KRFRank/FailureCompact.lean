import KRFRank.SymmetricSphere
import KRFRank.RankCompact

/-! # Compactness below real Ricci rank ten and reduction to a compact counterexample -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

open Whole
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

theorem Product.RicciFactor.compact_lt_ten {d : ℕ} (B : RicciFactor.{u} d κ)
    (hd : d < 10) : CompactSpace B.N := by
  by_contra hn
  obtain ⟨_,h₈,h₂,_⟩ := B.smaller_compact_failure hn
  omega

theorem AncientFlow.KappaSolution.compact_model_of_rank_lt_ten (h : F.KappaSolution J κ)
    {t : ℝ} (ht : t ≤ 0) {p : M} (hr : ricciRank (F.S.metric t) p < 10) :
    CompactModel F J κ (ricciRank (F.S.metric t) p) := by
  let : Inhabited M := ⟨Classical.arbitrary M⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := Comparison.Volume.secondCountableTopology_of_sigmaCompact (𝓡 n)
  obtain ⟨d,k,c,B,he,_,hc,hr',hm⟩ := h.cover_model
  rw [hr' _ ht] at hr ⊢
  let : CompactSpace B.N := B.compact_lt_ten hr
  obtain ⟨hsc,hdesc⟩ := h.descend_compact_factor B hm
  exact ⟨hsc,k,c,B,he,hc,inferInstance,hdesc⟩

/-- In every dimension, failure produces a compact counterexample of no greater
real dimension than the Ricci rank. A noncompact source loses at least two dimensions. -/
theorem AncientFlow.KappaSolution.failure_to_compact (h : F.KappaSolution J κ)
    (hf : ¬ Classification F J) {t : ℝ} (ht : t ≤ 0) (p : M) :
    ∃ d, 8 ≤ d ∧ Even d ∧ d ≤ ricciRank (F.S.metric t) p ∧ d ≤ n ∧
      (¬ CompactSpace M → d + 2 ≤ n) ∧ CompactFailure.{u} d := by
  let : Inhabited M := ⟨Classical.arbitrary M⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := Comparison.Volume.secondCountableTopology_of_sigmaCompact (𝓡 n)
  obtain ⟨d,k,c,B,he,hd,_,hr,hm⟩ := h.cover_model
  have heq := hr t ht p
  by_cases hc : CompactSpace B.N
  · have hp : 6 ≤ d := le_of_not_gt fun hl => hf (h.theorem_3_3_of_rank_lt_six ht
      (heq.trans_lt hl))
    obtain ⟨hsc,hdesc⟩ := h.descend_compact_factor B hm
    have hb : CompactFailure.{u} d := by
      refine ⟨c,B,hc,fun hB => hf (.inr ⟨hsc,d,k,c,B,by omega,he,?_,hdesc⟩)⟩
      exact (B.symmetric_iff_parallel (by omega)).mpr (B.solution.classification_iff_parallel_past.mp hB)
    refine ⟨d,hb.at_least_eight,hd,heq.ge,by omega,?_,hb⟩
    intro hn
    have hne : k ≠ 0 := by
      rintro rfl
      exact hn hdesc.compact_zero
    omega
  obtain ⟨m,h₈,h₂,hm',hb⟩ := B.smaller_compact_failure hc
  exact ⟨m,h₈,hm',by omega,by omega,fun _ => by omega,hb⟩

end AncientKRF
end
