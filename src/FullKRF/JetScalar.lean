import FullKRF.PointedCloseness
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar
import DifferentialGeometry.Geometry.Neck.StandardCap.DerivativeBounds

/-! # Uniform scalar comparison from two derivatives and a bound on the target Ricci tensor -/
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
open DifferentialGeometry.Geometry.Metric.Convergence.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.RicciFlow

def scalarError (n : ℕ) := (n:ℝ)^2 * (864 + 2 * (432*n + 4*(n:ℝ)^3))

omit [SigmaCompactSpace M] in
theorem jet_scalar (g h : SmoothRiemannianMetric (𝓡 n) M) (x : M) {ε : ℝ}
    (hε : 0 ≤ ε) (he : ε ≤ 1) (hs : (n:ℝ)*ε ≤ 1/2)
    (hj : ∀ j : ℕ, j ≤ 2 → metricDerivNorm j h g g x ≤ ε)
    (hr : ∀ v, |ricciTensor h x v v| ≤ 2*(n:ℝ)^3*h.inner x v v) :
    |metricScalarAt h x - metricScalarAt g x| ≤ scalarError n * ε := by
  have hsmall : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)*ε ≤ 1/2 := by
    rwa [finrank_euclideanSpace_fin]
  have heq := metricUniformEquivalentOn_singleton_two_of_metricDerivNorm_le g h x hsmall
    (hj 0 (by decide))
  have hbound (k : ℕ) (hk : k+1 ≤ 2) : MetricCovDerivOrderBoundOn {x} (k+1) h g ε := by
    rintro y (rfl : y = x)
    rw [← metricDerivNorm_succ_eq_metricCovDerivNorm g h _ k]
    exact hj _ hk
  have hb (v : TangentSpace (𝓡 n) x) :
      |ricciTensor g x v v| ≤ (432*n + 4*(n:ℝ)^3)*g.inner x v v := by
    have ht := Neck.StandardCap.ricciTensor_sub_le_of_jetBounds g h heq (hbound 0 (by decide))
      (hbound 1 (by decide)) (mem_singleton x) v v
    have hv := metric_inner_self_nonneg g x v
    rw [finrank_euclideanSpace_fin,mul_assoc,Real.mul_self_sqrt hv] at ht
    have hh : DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC 2 ε ε ≤ 432 := by
      unfold DifferentialGeometry.Geometry.Curvature.Bounds.riemannDiffC
      nlinarith
    have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)) hv
    have h₁ := ht.trans hh'
    have h₂ := (hr v).trans (mul_le_mul_of_nonneg_left ((heq.2 x (mem_singleton x) v).2) (by positivity))
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  simpa only [finrank_euclideanSpace_fin,scalarError] using
    metricScalar_difference_le_relative_two_jets g h x hε he hsmall hj hb

end Paper
end AncientKRF
end
