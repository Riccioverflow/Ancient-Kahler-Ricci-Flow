import FullKRF.OverlapAtlas

/-! # Choice of a uniform comparison error for (3.2) from geometric overlap data -/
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


/-- The outstanding uniform geometric input to the path argument. This
asks for marked factors and overlap matches only. It imposes no bound
on scalar curvature and contains no path estimates. -/
def UniformMatches (m : ℕ) (κ : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∃ b : ℝ, 0 < b ∧
    ∀ (ε c : ℝ), 0 < ε → ε ≤ b → 0 < c →
    ∀ (n : ℕ), n = 2*m →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M),
      RiemannianMetricComplete G → IsKahler G J → HighModels G J m κ c ε →
        OverlapAtlas G J m κ c ε a

/-- The resulting uniform period estimates. The constants are chosen
before the manifold and before the high-curvature threshold c. -/
theorem UniformMatches.constants (h : UniformMatches.{u} m κ) (hm : 0 < m)
    {α : ℝ} (hα : 0 < α) (hh : α ≤ 1/2) :
    ∃ ε a : ℝ, 0 < ε ∧ Margins m α a (chartCost m * ε) ∧
    ∀ (c : ℝ), 0 < c → ∀ (n : ℕ), n = 2*m →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
      (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M),
      RiemannianMetricComplete G → IsKahler G J → HighModels G J m κ c ε →
        MatchedPeriods (metricScalarAt G) c m a (chartCost m * ε) := by
  obtain ⟨a,ha,ha',hb⟩ := margins_exist hm hα hh
  obtain ⟨b,hb₀,ht⟩ := h a ha ha'
  let C := chartCost m
  let ε := min b (min (leafThreshold m (a/2)) (α / (8*(C+1))))
  have hc : 0 ≤ C := chartCost_nonneg _
  have hp := leafThreshold_pos m (a/2)
  have he : 0 < ε := by unfold ε; positivity
  have hs : ε ≤ b ∧ ε ≤ leafThreshold m (a/2) ∧ ε ≤ α / (8*(C+1)) :=
    ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hsmall : C * ε < α/8 := by
    have := (le_div_iff₀ (by positivity : 0 < 8*(C+1))).mp hs.2.2
    linarith only [this,he]
  refine ⟨ε,a,he,hb _ (mul_nonneg hc he.le) hsmall,?_⟩
  intro c hc n hn M _ _ _ _ _ _ G J hg k hd
  exact (ht ε c he hs.1 hc n hn M G J hg k hd).periods hn k ha hs.2.1

end Paper
end AncientKRF
end
