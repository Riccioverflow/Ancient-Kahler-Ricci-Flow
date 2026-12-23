import FullKRF.ReverseMetric
import KRFComplex.Intrinsic

/-! # Comparing the intrinsic complex error in two nearby metrics -/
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

local notation "V" => EuclideanSpace ℝ (Fin n)

omit [T2Space M] in
theorem complex_distortion (z : M)
    (ha : ∀ v : V, |A.inner z v v - G.inner z v v| ≤ 1/2 * G.inner z v v)
    (hk : ∀ v : V, Real.sqrt (G.inner z (K z v - J z v) (K z v - J z v)) ≤
      δ/2 * Real.sqrt (G.inner z v v)) (v : V) :
    A.inner z (J z v - K z v) (J z v - K z v) ≤ δ^2 * A.inner z v v := by
  let w := K z v - J z v
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hk v) 2
  rw [Real.sq_sqrt (metric_inner_self_nonneg _ _ _),mul_pow,
    Real.sq_sqrt (metric_inner_self_nonneg _ _ _)] at hh
  have h₁ : A.inner z w w ≤ 2 * G.inner z w w := by
    linarith [(abs_le.mp (ha w)).2,metric_inner_self_nonneg G z w]
  have h₂ : G.inner z v v ≤ 2 * A.inner z v v := by
    linarith [(abs_le.mp (ha v)).1]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg δ)
  rw [show J z v - K z v = -w by unfold w; abel]
  simp only [map_neg,neg_apply,neg_neg]
  unfold w at *
  linarith

def inverseTolerance (n : ℕ) (ε : ℝ) : ℝ :=
  ε / ((n:ℝ)+(⌊ε⁻¹⌋₊:ℝ)+2)

theorem inverseTolerance_pos (n : ℕ) (he : 0 < ε) : 0 < inverseTolerance n ε := by
  unfold inverseTolerance
  positivity

theorem inverseTolerance_le (n : ℕ) (ε : ℝ) :
    (n:ℝ)*(inverseTolerance n ε)^2 + ((⌊ε⁻¹⌋₊:ℝ)+1)*(inverseTolerance n ε)^2 ≤ ε^2 := by
  let d : ℝ := (n:ℝ)+(⌊ε⁻¹⌋₊:ℝ)+2
  have hd : 0 < d := by unfold d; positivity
  have he : ε = d * inverseTolerance n ε := by
    unfold inverseTolerance
    exact (mul_div_cancel₀ ε hd.ne').symm
  have hh : (n:ℝ)+((⌊ε⁻¹⌋₊:ℝ)+1) ≤ d^2 := by
    have h : 1 ≤ d := by unfold d; linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) ⌊ε⁻¹⌋₊]
    have h' : (n:ℝ)+((⌊ε⁻¹⌋₊:ℝ)+1) ≤ d := by unfold d; linarith
    nlinarith
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq
    ((mul_pow d (inverseTolerance n ε) 2).symm.trans (congrArg (fun r : ℝ => r^2) he.symm))

end Paper
end AncientKRF
end
