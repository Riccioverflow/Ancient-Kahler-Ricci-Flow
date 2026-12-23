import FullKRF.FundamentalAtlas

/-! # Selecting the chart scale before choosing the quotient -/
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

/-- The quotient presentation already implies connectedness. The same
constant works for every upper radius, manifold and presentation. -/
theorem lemma_2_7_uniform (n : ℕ) (κ : ℝ) :
    ∃ δ : ℝ, δ ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ R : ℝ, 0 < R →
      ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
        [IsManifold (𝓡 n) ∞ X] [T2Space X] [SigmaCompactSpace X]
        {g : SmoothRiemannianMetric (𝓡 n) X},
        InRealModuli g κ → ∀ P : RealPresentation g,
        ∃ (p : ℕ → P.V) (r : ℕ → ℝ),
          (∀ i, r i ∈ Set.Icc (δ * R) R ∧ P.FundamentalChart (p i) (r i)) ∧
          (⋃ i, P.chart (p i) (r i)) = Set.univ := by
  refine ⟨chartScale n κ,chartScale_bounds n κ,?_⟩
  intro R hR X _ _ _ _ _ g h P
  let : ConnectedSpace X := P.surj.connectedSpace P.cover.continuous
  exact lemma_2_7 h P hR

end Paper
end AncientKRF
end
