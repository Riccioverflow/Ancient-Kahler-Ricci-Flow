import FullKRF.FlatKernel
import FullKRF.MarkedCoordinates

/-! # The squared length of a curvature value is the sum over the compact projections -/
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

open CurvatureTrace CompactBlock Whole
namespace ProductMarking
variable {m : ℕ} {D : MarkedFactors G J m} (h : ProductMarking J m κ D) (x : M)
local notation "V" => TangentSpace (𝓡 n) x

include h in
theorem curv_sum (u v w z : V) :
    G.inner x (operator G x u v w) z = ∑ i, D.part i x (operator G x u v w) z := by
  cases h with
  | mk F P nc hs S hd j hj =>
    have h := P.metric_split nc hs x (operator (F.S.metric 0) x u v w) z
    rw [P.flat_zero nc hs,map_zero,zero_apply,add_zero,← S.metric_sum] at h
    exact h

include h in
theorem part_bound (v : V) : ∑ i, D.part i x v v ≤ G.inner x v v := by
  obtain ⟨l,⟨E⟩⟩ := h.coordinates
  rw [E.metric]
  exact le_add_of_nonneg_right (metric_inner_self_nonneg _ _ _)

end ProductMarking

end Paper
end AncientKRF
end
