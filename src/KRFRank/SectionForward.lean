import KRFRank.SectionOpen
import KRFRank.SectionUniform
import KRFRank.SectionPreserved

/-! # Positivity at a point and preservation of strict positivity on compact slices -/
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

omit [ConnectedSpace M] [SigmaCompactSpace M] in
theorem TwoPlanes.SectionPositive.no_product {g : SmoothRiemannianMetric (𝓡 n) M}
    {x : M} (hk : IsKahler g J) (h : SectionPositive g J x) :
    ¬ ∃ e, ProductAt g J x e := by
  rintro ⟨e,he⟩
  obtain ⟨r,hr,hl⟩ := h
  exact (hr.trans_le (hl.sectional hk (he.orth 0 0) (he.orth 2 2) (he.orth 0 2))).ne'
    he.flat_section

theorem AncientFlow.KappaSolution.positive_iff_no_product_four (h : F.KappaSolution J κ)
    (hd : n = 4) {t : ℝ} (ht : t < 0) (x : M) :
    SectionPositive (F.S.metric t) J x ↔ ¬ ∃ e, ProductAt (F.S.metric t) J x e := by
  refine ⟨SectionPositive.no_product (h.kahler t ht.le),fun hh => ?_⟩
  have hc : CompactSpace M := by
    by_contra hn
    exact hh (h.pointwise_product_four hn hd ht.le x)
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  obtain ⟨r,hr,_,hl⟩ := uniform_section_lower (τ := fun _ : Unit => t)
    (b := fun _ => x) h.kahler h.bk hm continuous_const continuous_const (fun _ => ht)
    (fun _ hs => difference_nonneg h.kahler h.bk h.typeI hm hs.le) (fun _ => hh)
  exact ⟨r,hr,hl ()⟩

theorem AncientFlow.KappaSolution.positive_forward_four (h : F.KappaSolution J κ)
    (hd : n = 4) {a t : ℝ} (ha : a ≤ t) (ht : t < 0)
    (hp : ∀ x, SectionPositive (F.S.metric a) J x) :
    ∀ x, SectionPositive (F.S.metric t) J x := by
  have hn := fun x => (h.positive_iff_no_product_four hd (ha.trans_lt ht) x).mp (hp x)
  have hc : CompactSpace M := by
    by_contra hh
    exact hn _ (h.pointwise_product_four hh hd (ha.trans ht.le) (Classical.arbitrary M))
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  obtain ⟨r,hr,h1,hl⟩ := uniform_section_lower (τ := fun _ : M => a)
    (b := fun x => x) h.kahler h.bk hm continuous_const continuous_id (fun _ => ha.trans_lt ht)
    (fun _ hs => difference_nonneg h.kahler h.bk h.typeI hm hs.le) hn
  exact fun x => ⟨r,hr,section_preserved h.kahler h.bk h.typeI hm ha ht h1 hl x⟩

end AncientKRF
end
