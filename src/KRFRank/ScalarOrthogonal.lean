import KRFRank.OrthogonalScalar
import KRFRank.MinimalSoliton

/-! # Compact κ-solutions with spatially constant scalar curvature and positive orthogonal bisectional curvature -/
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


variable [CompactSpace M]

theorem AncientFlow.KappaSolution.constantHol_of_scalar [NeZero n] (h : F.KappaSolution J κ)
    {t : ℝ} (ht : t ≤ 0)
    (hr : ∀ x y, F.S.scalar t x = F.S.scalar t y) (hp : PositiveOrthogonalBK (F.S.metric t) J) :
    ∃ c > (0:ℝ), ConstantHol (F.S.metric t) J c := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let p : M := Classical.arbitrary M
  have ha : OrthogonalPositiveAt (F.S.metric t) J p := hp p
  obtain ⟨l,he⟩ := ha.einstein (h.kahler t ht) (h.bk t ht) hr
  have hl := he.positive (h.compact_ricci_positive t ht)
  refine ⟨_,?_,he.hol_constant_general ht hl h.kahler h.bk hp⟩
  positivity

theorem AncientFlow.KappaSolution.theorem_3_3_of_scalar_orthogonal (h : F.KappaSolution J κ)
    (hs : ∀ t ≤ (0:ℝ), ∃ a ≤ t, (∀ x y, F.S.scalar a x = F.S.scalar a y) ∧
      PositiveOrthogonalBK (F.S.metric a) J) : Classification F J := by
  by_cases hn : n < 6
  · exact h.theorem_3_3_low_dim hn
  let : NeZero n := ⟨by omega⟩
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  apply h.classification_iff_parallel_past.mpr
  intro t ht
  obtain ⟨a,ha,hr,hp⟩ := hs t ht
  obtain ⟨c,_,hc⟩ := h.constantHol_of_scalar (ha.trans ht) hr hp
  exact ⟨a,ha,hc.parallel (h.kahler a (ha.trans ht)) (F.complete a (ha.trans ht))⟩

end AncientKRF
end
