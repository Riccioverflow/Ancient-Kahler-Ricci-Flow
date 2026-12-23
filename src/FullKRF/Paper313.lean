import FullKRF.MatchingThreshold
import FullKRF.PairMatching
import FullKRF.ScalarDrop
import FullKRF.ModelMinimum

/-! # Uniform factor matching and its consequences for scalar curvature on complete connected Kähler manifolds -/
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
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

/-- Lemma 3.10. Both errors can be made smaller than any prescribed
positive tolerance, uniformly for all the factors over a given overlap. -/
theorem lemma_3_10 (m : ℕ) (κ : ℝ) : OverlapMatching.{u} m κ := by
  apply Overlap.uniform
  intro a r ha _ hr q
  obtain ⟨δ,hδ,hd,hc,hb⟩ := Overlap.matching_tolerance m a hr
  obtain ⟨i,hi,ht,ht',hg⟩ := q.matching_index ha hr hδ
  exact ⟨i,(q.entry i).matching (q.good i) ha hi ht ht' hδ hd hc hb hg⟩

/-- Proposition 3.12 with model charts required only where R ≥ 10. -/
theorem proposition_3_12 {m : ℕ} (hκ : 0 < κ) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (n : ℕ), n = 2*m →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M),
      RiemannianMetricComplete G → IsKahler G J → HighModels G J m κ 10 ε →
      ∀ p : M, metricScalarAt G p = 1 → ∀ z : M, metricScalarAt G z ≤ 20 := by
  by_cases hm : 0 < m
  · exact proposition_3_12_of_matches ((lemma_3_10 m κ).uniform hκ) hm
  refine ⟨1,zero_lt_one,?_⟩
  intro n _ X _ _ _ _ _ _ H L _ _ hh _ _ z
  exact (hh.low (by omega) z).le.trans (by norm_num)

/-- Theorem 3.13 with the threshold chosen before the manifold and point. -/
theorem theorem_3_13 {m : ℕ} (hκ : 0 < κ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (n : ℕ), n = 2*m →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M),
      RiemannianMetricComplete G → IsKahler G J → HighModels G J m κ 1 ε →
      ∀ p : M, 2 ≤ metricScalarAt G p → ∀ z : M,
        |metricScalarAt G z / metricScalarAt G p - 1| ≤ δ := by
  by_cases hm : 0 < m
  · exact theorem_3_13_of_matches ((lemma_3_10 m κ).uniform hκ) hm hδ
  refine ⟨1,zero_lt_one,?_⟩
  intro n _ X _ _ _ _ _ _ H L _ _ hh p hp
  exact False.elim ((hh.low (by omega) p).not_ge (le_trans (by norm_num) hp))

end Paper
end AncientKRF
end
