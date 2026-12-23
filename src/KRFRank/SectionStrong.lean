import KRFRank.SectionSpatial
import KRFRank.SectionForward

/-! # A zero real section anywhere gives product curvature at all earlier points -/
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


open TwoPlanes


theorem AncientFlow.KappaSolution.positive_spreads_four (h : F.KappaSolution J κ)
    (hd : n = 4) {a t : ℝ} (ha : a ≤ t) (ht : t < 0)
    {x : M} (hp : SectionPositive (F.S.metric a) J x) :
    ∀ y, SectionPositive (F.S.metric t) J y := by
  have hc : CompactSpace M := by
    by_contra hn
    exact hp.no_product (h.kahler a (ha.trans ht.le)) (h.pointwise_product_four hn hd (ha.trans ht.le) x)
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  exact h.positive_forward_four hd ha ht (spread_spatial h.kahler hm
    (fun _ hs => difference_nonneg h.kahler h.bk h.typeI hm hs.le) (ha.trans_lt ht) hp)

theorem AncientFlow.KappaSolution.product_past_four (h : F.KappaSolution J κ)
    (hd : n = 4) {t : ℝ} (ht : t < 0) {x : M}
    (hp : ∃ e, ProductAt (F.S.metric t) J x e) :
    ∀ a ≤ t, ∀ y, ∃ e, ProductAt (F.S.metric a) J y e := by
  intro a ha y
  by_contra hn
  have hy := (h.positive_iff_no_product_four hd (ha.trans_lt ht) y).mpr hn
  exact (h.positive_spreads_four hd ha ht hy x).no_product (h.kahler t ht.le) hp

/-- The two alternatives are disjoint. In the second alternative the
frames may depend on space and time. -/
theorem AncientFlow.KappaSolution.positive_or_product_past_four (h : F.KappaSolution J κ)
    (hd : n = 4) :
    (CompactSpace M ∧ ∀ t < (0:ℝ), ∀ x : M, ∀ u v : TangentSpace (𝓡 n) x,
      (F.S.metric t).inner x u u = 1 → (F.S.metric t).inner x v v = 1 →
      (F.S.metric t).inner x u v = 0 → 0 < paperRm (F.S.metric t) x u v u v) ∨
    ∃ b < (0:ℝ), ∀ t ≤ b, ∀ x, ∃ e, ProductAt (F.S.metric t) J x e := by
  by_cases hs : ∀ t < (0:ℝ), ∀ x, ¬ ∃ e, ProductAt (F.S.metric t) J x e
  · left
    have hc : CompactSpace M := by
      by_contra hn
      exact hs (-1) (by norm_num) _ (h.pointwise_product_four hn hd (by norm_num : (-1:ℝ) ≤ 0)
        (Classical.arbitrary M))
    exact ⟨hc,fun t ht x => Classical.byContradiction fun hh =>
      hs _ ht x ((h.product_iff_section_four hd ht x).mpr hh)⟩
  push Not at hs
  obtain ⟨b,hb,x,e,he⟩ := hs
  exact Or.inr ⟨b,hb,h.product_past_four hd hb (x := x) ⟨e,he⟩⟩

end AncientKRF
end
