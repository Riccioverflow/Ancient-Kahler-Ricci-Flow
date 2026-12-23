import FullKRF.PointedBounds
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity

/-! # General-dimensional change of reference for inverse comparison maps -/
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
open DifferentialGeometry.Geometry.Metric.Convergence
/-- Adapted to all Euclidean model dimensions from the reference change
argument in DifferentialGeometry's MetricFamilyShift, Apache 2.0. -/
theorem reverse_jets {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    {gs : ℕ → SmoothRiemannianMetric (𝓡 n) M} {g gRef : SmoothRiemannianMetric (𝓡 n) M}
    (hconv : MetricCInfConvergenceOnCompacts gs g gRef)
    {K : Set M} (hK : IsCompact K) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ q : ℕ, q ≤ p →
      metricDerivNorm q g (gs i) (gs i) x ≤ ε := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨u, hu, hKu, hcl⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨δ, hδ, hδ1, hdim, hbudget⟩ :=
    CovariantDerivative.Norm.exists_metric_reference_change_delta (E := (EuclideanSpace ℝ (Fin n))) p hε
  obtain ⟨N, hN⟩ := (hconv.change_reference g) (closure u) hcl p δ hδ
  filter_upwards [eventually_ge_atTop N] with i hi x hx q hq
  apply CovariantDerivative.Norm.metric_deriv_norm_reference_change_le hu g (gs i) g p hδ.le
    hδ1.le hdim hbudget
  · intro y _ r _
    rw [DerivativeNorm.metricDerivNorm_self]
    exact hδ.le
  · intro y hy r hr
    exact (CovariantDerivative.derivNorm_le_sup hcl hr (gs i) g g (subset_closure hy)).trans
      (hN i hi).le
  · exact hKu hx
  · exact hq

end Paper
end AncientKRF
end
