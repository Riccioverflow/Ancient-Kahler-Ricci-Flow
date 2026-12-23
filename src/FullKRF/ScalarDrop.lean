import FullKRF.UniformMatches

/-! # Proposition 3.12 and Theorem 3.13 reduced to uniform matching of factors with their periods -/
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
variable {m : ℕ} {a e ε : ℝ} {x z : M}


/-- Conditional reduction of Proposition 3.12. -/
theorem proposition_3_12_of_matches (h : UniformMatches.{u} m κ) (hm : 0 < m) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (n : ℕ), n = 2*m →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M),
      RiemannianMetricComplete G → IsKahler G J → HighModels G J m κ 10 ε →
      ∀ p : M, metricScalarAt G p = 1 → ∀ z : M, metricScalarAt G z ≤ 20 := by
  obtain ⟨ε,a,he,h₀,hp⟩ := h.constants hm (α := 1/2) (by norm_num) le_rfl
  refine ⟨ε,he,?_⟩
  intro n hn M _ _ _ _ _ _ G J hg k hc p h₁ z
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have ht := hp 10 (by norm_num) n hn M G J hg k hc
  exact (ht.twenty h₀ (metricScalar_smooth G).continuous h₁ z).le

/-- Conditional reduction of Theorem 3.13 with the dimension and δ
fixed before choosing the manifold, basepoint or comparison charts. -/
theorem theorem_3_13_of_matches (h : UniformMatches.{u} m κ) (hm : 0 < m)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (n : ℕ), n = 2*m →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M),
      RiemannianMetricComplete G → IsKahler G J → HighModels G J m κ 1 ε →
      ∀ p : M, 2 ≤ metricScalarAt G p → ∀ z : M,
        |metricScalarAt G z / metricScalarAt G p - 1| ≤ δ := by
  obtain ⟨hd,hb,_⟩ := relativeDrop_bounds hδ
  obtain ⟨ε,a,he,h₀,hp⟩ := h.constants hm hd (hb.trans (by norm_num))
  refine ⟨ε,he,?_⟩
  intro n hn M _ _ _ _ _ _ G J hg k hc p h₂ z
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have ht := hp 1 zero_lt_one n hn M G J hg k hc
  exact ht.relative hδ h₀ (metricScalar_smooth G).continuous h₂ z

end Paper
end AncientKRF
end
