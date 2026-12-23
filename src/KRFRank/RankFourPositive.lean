import KRFRank.ProductClassification
import KRFRank.RankFourAlternative

/-! # Only the strictly positive sectional case can remain in real Ricci rank four -/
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


theorem AncientFlow.KappaSolution.positive_of_failure_four (h : F.KappaSolution J κ)
    (hd : n = 4) (hn : ¬ Classification F J) :
    CompactSpace M ∧ ∀ t < (0:ℝ), ∀ x : M, ∀ u v : TangentSpace (𝓡 n) x,
      (F.S.metric t).inner x u u = 1 → (F.S.metric t).inner x v v = 1 →
      (F.S.metric t).inner x u v = 0 → 0 < paperRm (F.S.metric t) x u v u v := by
  rcases h.positive_or_product_past_four hd with hpos|⟨b,hb,hp⟩
  · exact hpos
  exact (hn (h.theorem_3_3_of_product_four hd hb (hp b le_rfl (Classical.arbitrary M)))).elim

theorem AncientFlow.KappaSolution.rank_four_positive (h : F.KappaSolution J κ)
    {s : ℝ} (hs : s ≤ 0) {p : M} (hr : ricciRank (F.S.metric s) p = 4) :
    Classification F J ∨
    (SimplyConnectedSpace M ∧ ∃ (k : ℕ) (B : RicciFactor.{u} 4 (κ / 4^k)),
      n = 4 + 2*k ∧ CompactSpace B.N ∧ Product.Models B k F J ∧
      ¬ CompactHermitianSymmetric B.flow B.complex ∧
      (∀ t < (0:ℝ), ∀ x : B.N, ∀ u v : TangentSpace (𝓡 4) x,
         (B.flow.S.metric t).inner x u u = 1 → (B.flow.S.metric t).inner x v v = 1 →
         (B.flow.S.metric t).inner x u v = 0 → 0 < paperRm (B.flow.S.metric t) x u v u v)) := by
  by_cases hh : Classification F J
  · exact Or.inl hh
  obtain ⟨hsc,k,B,he,hc,hm⟩ := h.rank_four_compact hs hr
  have hn : ¬ CompactHermitianSymmetric B.flow B.complex := fun hB =>
    hh (Or.inr ⟨hsc,4,k,_,B,by decide,he,hB,hm⟩)
  refine Or.inr ⟨hsc,k,B,he,hc,hm,hn,?_⟩
  have hB : ¬ Classification B.flow B.complex := fun hB =>
    hn ((B.symmetric_iff_parallel (by decide)).mpr
      (B.solution.classification_iff_parallel_past.mp hB))
  exact (B.solution.positive_of_failure_four rfl hB).2

end AncientKRF
end
