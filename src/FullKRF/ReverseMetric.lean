import FullKRF.ComparisonStretch
import FullKRF.ReverseJets
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross

/-! # All metric derivatives on the inverse chart, measured with the pulled metric -/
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
variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {x : M} {y : N} {ε r δ : ℝ}
    {J : TangentJ (𝓡 n) M} {L : TangentJ (𝓡 n) N}
    {A : SmoothRiemannianMetric (𝓡 n) M} {K : TangentJ (𝓡 n) M}
open TopologicalSpace DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup TensorField.tangentSpaceNormedSpace

namespace PointedComparison

variable (C : PointedComparison G x H y ε)

theorem reverse_norm [SigmaCompactSpace M] (ha : C.pulled = A.restrictOpen C.U)
    (z : C.U) (i : ℕ) :
    metricDerivNorm i C.reverse.pulled C.reverse.reference C.reverse.reference (C.φ z) =
      metricDerivNorm i G A A z.val := by
  let : SigmaCompactSpace C.U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 n) C.U.isOpen)
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : IsManifold (𝓡 n) 2 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : IsManifold (𝓡 n) 1 N := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : IsManifold (𝓡 n) 2 N := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  have he : pullbackMetricCross C.reverse.pulled C.φ = G.restrictOpen C.U :=
    Metric.Pullback.Diffeomorph.pullbackMetricCross_pullbackMetricCross_symm
      (G.restrictOpen C.U) C.φ
  have ht : pullbackMetricCross C.reverse.reference C.φ = A.restrictOpen C.U := ha
  refine (metricDerivNorm_pullbackCross C.reverse.pulled C.reverse.reference
    C.reverse.reference C.φ i z).symm.trans ?_
  rw [he,ht,DerivativeNorm.Restriction.metricDerivNorm_restrictOpen]

theorem reverse_metric_error [SigmaCompactSpace M] (ha : C.pulled = A.restrictOpen C.U)
    (h : ∀ z : C.U, ∀ i ≤ ⌊ε⁻¹⌋₊, metricDerivNorm i G A A z.val ≤ δ) (w : C.V) :
    C.reverse.errorSq w ≤ ((⌊ε⁻¹⌋₊:ℝ)+1)*δ^2 := by
  obtain ⟨z,rfl⟩ := C.φ.surjective w
  rw [C.reverse.sum_error]
  have hle (i : ℕ) (hi : i ∈ Finset.range (⌊ε⁻¹⌋₊ + 1)) :
      metricDerivNorm i C.reverse.pulled C.reverse.reference C.reverse.reference (C.φ z) ^ 2 ≤ δ^2 := by
    rw [C.reverse_norm ha]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (h z i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) 2
  exact (Finset.sum_le_sum hle).trans_eq (by simp)

end PointedComparison

end Paper
end AncientKRF
end
