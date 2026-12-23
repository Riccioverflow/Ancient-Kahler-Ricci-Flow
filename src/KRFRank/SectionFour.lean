import KRFRank.NullSection
import KRFRank.PairContact
import KRFRank.OperatorFour

/-! # Pointwise dichotomy on a complex surface: positive sectional curvature or a product tensor -/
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

variable {g : SmoothRiemannianMetric (𝓡 n) M} {x : M}

omit [ConnectedSpace M] [SigmaCompactSpace M] [T2Space M] in
theorem TwoPlanes.ProductAt.flat_section {e : Fin 4 → TangentSpace (𝓡 n) x}
    (h : ProductAt g J x e) : paperRm g x (e 0) (e 2) (e 0) (e 2) = 0 := by
  rw [h.formula]
  norm_num [area,h.orth]

theorem AncientFlow.KappaSolution.product_of_flat_section_four (h : F.KappaSolution J κ)
    (hd : n = 4) {t : ℝ} (ht : t < 0) {x : M} {u v : TangentSpace (𝓡 n) x}
    (hu : (F.S.metric t).inner x u u = 1) (hv : (F.S.metric t).inner x v v = 1)
    (ho : (F.S.metric t).inner x u v = 0)
    (hz : paperRm (F.S.metric t) x u v u v ≤ 0) :
    ∃ e, ProductAt (F.S.metric t) J x e := by
  by_cases hc : CompactSpace M
  · have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
    let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by omega⟩
    have hp := fun (s : ℝ) (hs : s ≤ t) =>
      difference_nonneg h.kahler h.bk h.typeI hm (hs.trans ht.le)
    have hr : NullReaction (F.S.metric t) J x :=
      fun _ _ hw hh => contact_unscaled h.kahler ht hp hw hh
    have hk := h.kahler t ht.le
    have hs := (hk.identities x).section_of_difference (hp t le_rfl x) u v
    exact product_of_sectional_zero hk (h.bk t ht.le x) hm (hp t le_rfl x) hr hu hv ho
      (hz.antisymm hs)
  exact h.pointwise_product_four hc hd ht.le x

/-- At every negative time, failure of strict positivity on even one real
two-plane determines the entire curvature tensor at the same point. -/
theorem AncientFlow.KappaSolution.product_iff_section_four (h : F.KappaSolution J κ)
    (hd : n = 4) {t : ℝ} (ht : t < 0) (x : M) :
    (∃ e, ProductAt (F.S.metric t) J x e) ↔
      ¬ ∀ u v : TangentSpace (𝓡 n) x, (F.S.metric t).inner x u u = 1 →
        (F.S.metric t).inner x v v = 1 → (F.S.metric t).inner x u v = 0 →
        0 < paperRm (F.S.metric t) x u v u v := by
  constructor
  · rintro ⟨e,he⟩ hp
    exact (hp _ _ (he.orth 0 0) (he.orth 2 2) (he.orth 0 2)).ne' he.flat_section
  intro hh
  push Not at hh
  obtain ⟨u,v,hu,hv,ho,hz⟩ := hh
  exact h.product_of_flat_section_four hd ht hu hv ho hz

end AncientKRF
end
