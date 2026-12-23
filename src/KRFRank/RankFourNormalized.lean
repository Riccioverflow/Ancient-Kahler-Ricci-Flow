import KRFRank.HodgeClassification
import KRFRank.NormalizedVariation
import KRFRank.ScalarRank

/-! # Normalized flow on the remaining compact rank-four factor -/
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


open TwoPlanes Backward


open DifferentialGeometry.Geometry.Operator

theorem AncientFlow.KappaSolution.normalized_of_failure_four
    (h : F.KappaSolution J κ) (hd : n = 4) (hn : ¬ Classification F J) :
    CompactSpace M ∧ (∃ T, NormalizedSurface F J T) ∧
      ∃ b < (0:ℝ), ∀ t ≤ b, ∃ x, gradientFun (F.S.metric t) (F.S.scalar t) x ≠ 0 := by
  obtain ⟨hc,_⟩ := h.positive_of_failure_four hd hn
  have hz : ricciDiscriminant (F.S.metric 0) = 0 :=
    Classical.byContradiction fun hne => hn (h.theorem_3_3_of_discriminant_four hd le_rfl hne)
  refine ⟨hc,h.normalized_four hd hz,?_⟩
  have hg := mt (h.classification_iff_scalar_four hd).mpr hn
  push Not at hg
  obtain ⟨q,hq,hg⟩ := hg
  exact ⟨q-1,by linarith,fun t ht => hg t (by linarith)⟩

theorem AncientFlow.KappaSolution.rank_four_normalized (h : F.KappaSolution J κ)
    {s : ℝ} (hs : s ≤ 0) {p : M} (hr : ricciRank (F.S.metric s) p = 4) :
    Classification F J ∨
    (SimplyConnectedSpace M ∧ ∃ (k : ℕ) (B : RicciFactor.{u} 4 (κ / 4^k)),
      n = 4 + 2*k ∧ CompactSpace B.N ∧ Product.Models B k F J ∧
      (∀ t < (0:ℝ), ∀ x : B.N, ∀ u v : TangentSpace (𝓡 4) x,
         (B.flow.S.metric t).inner x u u = 1 → (B.flow.S.metric t).inner x v v = 1 →
         (B.flow.S.metric t).inner x u v = 0 → 0 < paperRm (B.flow.S.metric t) x u v u v) ∧
      (∃ T, NormalizedSurface B.flow B.complex T) ∧
      ∃ b < (0:ℝ), ∀ t ≤ b, ∃ x,
        gradientFun (B.flow.S.metric t) (B.flow.S.scalar t) x ≠ 0) := by
  rcases h.rank_four_positive hs hr with hh|⟨hsc,k,B,he,hc,hm,hn,hp⟩
  · exact Or.inl hh
  have hB : ¬ Classification B.flow B.complex := fun hB =>
    hn ((B.symmetric_iff_parallel (by decide)).mpr
      (B.solution.classification_iff_parallel_past.mp hB))
  exact Or.inr ⟨hsc,k,B,he,hc,hm,hp,(B.solution.normalized_of_failure_four rfl hB).2⟩

end AncientKRF
end
