import FullKRF.FiniteRealFactors

/-! # Lemma 2.13 in arbitrary dimension with a threshold independent of the group and noncollapsing constant -/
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
namespace Paper
universe u v
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false




/-- The result holds for every pair of presentations of this form, including the
presentations of members of the moduli space in Definition 2.5. -/
theorem lemma_2_13 (n : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    (P : RealPresentation G) (Q : RealPresentation H),
    ∀ {x : M} {y : N} {ε : ℝ}, ε ≤ e → RealClose G x H y ε → P.N.Isometric Q.N := by
  obtain ⟨I,hI,A,hA⟩ := RealFactor.finite_up_to.{u} n
  obtain ⟨J,hJ,B,hB⟩ := RealFactor.finite_up_to.{v} n
  obtain ⟨e,hp,he⟩ := lemma_2_13_of_finite_factors n A B
  refine ⟨e,hp,?_⟩
  intro M _ _ _ _ G N _ _ _ _ H P Q x y ε hε hxy
  have ha := P.dim
  have hb := Q.dim
  exact he P Q (hA _ (by omega)) (hB _ (by omega)) hε hxy

end Paper
end AncientKRF
end
