import KRFRank.ScalarCriterion

/-! # The remaining compact alternatives in real Ricci rank four -/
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


open Symmetry DifferentialGeometry.Geometry.Operator

/-- This is a restriction on any failure of classification in rank four.
The second alternative still requires a rigidity argument on a compact
complex surface. -/
theorem AncientFlow.KappaSolution.rank_four_alternative (h : F.KappaSolution J κ)
    {s : ℝ} (hs : s ≤ 0) {p : M} (hr : ricciRank (F.S.metric s) p = 4) :
    Classification F J ∨
    (SimplyConnectedSpace M ∧ ∃ (k : ℕ) (B : RicciFactor.{u} 4 (κ / 4^k)),
      n = 4 + 2*k ∧ CompactSpace B.N ∧ Product.Models B k F J ∧
      ¬ CompactHermitianSymmetric B.flow B.complex ∧
      ((∀ t < (0:ℝ), ∀ x : B.N, ∀ u v : TangentSpace (𝓡 4) x,
         (B.flow.S.metric t).inner x u u = 1 → (B.flow.S.metric t).inner x v v = 1 →
         (B.flow.S.metric t).inner x u v = 0 → 0 < paperRm (B.flow.S.metric t) x u v u v) ∨
       (∃ b < (0:ℝ), ∀ t ≤ b,
         (∀ x, ∃ e, ProductAt (B.flow.S.metric t) B.complex x e) ∧
         ∃ x, gradientFun (B.flow.S.metric t) (B.flow.S.scalar t) x ≠ 0))) := by
  by_cases hh : Classification F J
  · exact Or.inl hh
  obtain ⟨hsc,k,B,he,hc,hm⟩ := h.rank_four_compact hs hr
  have hn : ¬ CompactHermitianSymmetric B.flow B.complex := fun hB =>
    hh (Or.inr ⟨hsc,4,k,_,B,by decide,he,hB,hm⟩)
  refine Or.inr ⟨hsc,k,B,he,hc,hm,hn,?_⟩
  rcases B.solution.positive_or_product_past_four rfl with hpos|⟨b,hb,hp⟩
  · exact Or.inl hpos.2
  have hB : ¬ Classification B.flow B.complex := fun hB =>
    hn ((B.symmetric_iff_parallel (by decide)).mpr
      (B.solution.classification_iff_parallel_past.mp hB))
  have hgrad := mt (B.solution.classification_iff_scalar_past_four rfl hb
    (hp b le_rfl (Classical.arbitrary B.N))).mpr hB
  push Not at hgrad
  obtain ⟨q,_,hq⟩ := hgrad
  exact Or.inr ⟨min b q,(min_le_left _ _).trans_lt hb,fun t ht =>
    ⟨hp _ (ht.trans (min_le_left _ _)),hq _ (ht.trans (min_le_right _ _))⟩⟩

end AncientKRF
end
