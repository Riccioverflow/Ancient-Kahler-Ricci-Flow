import FullKRF.FundamentalAtlas
import FullKRF.RealLocalQuotient

/-! # Small fundamental charts centered at any prescribed lift -/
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

namespace Atlas

/-- Unlike the uniform atlas, the center is prescribed and the radius can
depend on the center. Only the finite orbit of this point is used. -/
theorem separated_at {Γ V : Type*} [Group Γ] [Finite Γ] [NormedAddCommGroup V]
    (ρ : Γ →* (V ≃ᵢ V)) (p : V) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Separated ρ p r := by
  change ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a, ρ a p ≠ p → 500*r ≤ disp ρ p a
  rw [Filter.eventually_all]
  intro a
  by_cases ha : ρ a p = p
  · exact Eventually.of_forall fun _ h => False.elim (h ha)
  have hd : 0 < disp ρ p a := dist_pos.mpr ha
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < disp ρ p a / 500 by positivity))]
    with r hr _
  exact le_of_lt (by linarith only [show r < disp ρ p a / 500 from hr])

end Atlas

omit [SigmaCompactSpace M] [T2Space M] in
theorem RealPresentation.fundamental_at (P : RealPresentation G) (p : P.V) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), P.FundamentalChart p r := by
  let := P.finite
  filter_upwards [Atlas.separated_at P.baseAction p,self_mem_nhdsWithin] with r hr hpos
  exact P.fundamental hpos hr

end Paper
end AncientKRF
end
