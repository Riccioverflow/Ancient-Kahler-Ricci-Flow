import KRFRank.SectionStrong
import KRFRank.ProductParallel
import KRFRank.ParallelCriterion

/-! # Reduction of the product branch on a complex surface to one scalar gradient -/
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


open Symmetry DifferentialGeometry.Geometry.Operator Harnack.Jets

theorem AncientFlow.KappaSolution.mixed_of_product_four (h : F.KappaSolution J κ)
    (hd : n = 4) {t : ℝ} (ht : t < 0) {x : M}
    {e : Fin 4 → TangentSpace (𝓡 n) x} (he : ProductAt (F.S.metric t) J x e) :
    VanishingMixed (F.S.metric t) x e := by
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  have hn (s : ℝ) (hs : s < 0) (y : M) (z w : TangentSpace (𝓡 n) y) :
      0 ≤ paperRm (F.S.metric s) y z w z w := by
    by_cases hc : CompactSpace M
    · exact ((h.kahler s hs.le).identities y).section_of_difference
        (difference_nonneg h.kahler h.bk h.typeI hm hs.le y) z w
    exact h.sectional_nonnegative_four hc hd hs.le y z w
  intro a b hv
  exact mixed_derivative (h.kahler _ ht.le) (h.bk _ ht.le)
    (h.product_past_four hd ht (x := x) ⟨e,he⟩ t le_rfl) he hv (mixed_rough hm hn ht he hv)

theorem AncientFlow.KappaSolution.scalar_criterion_at_four (h : F.KappaSolution J κ)
    (hd : n = 4) {t : ℝ} (ht : t < 0) {x : M}
    (hp : ∃ e, ProductAt (F.S.metric t) J x e) :
    metricNabla0S (F.S.metric t) (metricRm04 (F.S.metric t)) x = 0 ↔
      gradientFun (F.S.metric t) (F.S.scalar t) x = 0 := by
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  obtain ⟨e,he⟩ := hp
  exact ⟨he.toAdapted.scalar_of_parallel hm,
    (h.mixed_of_product_four hd ht he).parallel_of_scalar he.toAdapted hm⟩

theorem AncientFlow.KappaSolution.product_density_past (h : F.KappaSolution J κ)
    (hd : n = 4) {b : ℝ} (hb : b < 0) {p : M}
    (hp : ∃ e, ProductAt (F.S.metric b) J p e) {t : ℝ} (ht : t ≤ b) (x : M) :
    ScalarJet F.S t x (productDensity F) (F.S.scalar t x * productDensity F t x) := by
  obtain ⟨e,he⟩ := h.product_past_four hd hb hp t ht x
  exact density_jet h (ht.trans_lt hb) (by simpa using hd) he
    (h.mixed_of_product_four hd (ht.trans_lt hb) he)

/-- One zero sectional curvature at one negative time is enough to
replace the full curvature parallelism criterion by its scalar analogue. -/
theorem AncientFlow.KappaSolution.classification_iff_scalar_past_four (h : F.KappaSolution J κ)
    (hd : n = 4) {b : ℝ} (hb : b < 0) {p : M}
    (hp : ∃ e, ProductAt (F.S.metric b) J p e) :
    Classification F J ↔ ∀ t ≤ (0:ℝ), ∃ a ≤ t, ∀ x,
      gradientFun (F.S.metric a) (F.S.scalar a) x = 0 := by
  have he (a : ℝ) (ha : a ≤ b) : ParallelCurvature (F.S.metric a) ↔
      ∀ x, gradientFun (F.S.metric a) (F.S.scalar a) x = 0 :=
    forall_congr' fun x => h.scalar_criterion_at_four hd (ha.trans_lt hb)
      (h.product_past_four hd hb hp a ha x)
  constructor
  · intro hc t ht
    exact ⟨min t b,min_le_left _ _,(he _ (min_le_right _ _)).mp
      (hc.parallel ((min_le_left t b).trans ht))⟩
  intro hs
  apply h.classification_iff_parallel_past.mpr
  intro t ht
  obtain ⟨a,ha,hg⟩ := hs (min t b) ((min_le_left _ _).trans ht)
  exact ⟨a,ha.trans (min_le_left _ _),(he a (ha.trans (min_le_right _ _))).mpr hg⟩

end AncientKRF
end
