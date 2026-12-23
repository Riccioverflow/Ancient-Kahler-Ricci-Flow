/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowHeatTest.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for H03: use the closed ancient Kähler flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/
import KRFShrinker.Limit

/-! # The limiting Perelman density is a viscosity subsolution -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open Set

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel

local notation "E₀" => EuclideanSpace ℝ (Fin n)
local notation "N₀" => Module.finrank ℝ E₀

variable (c : Seed B)

def chartWeight (ℓ : ℝ → (space c).M → ℝ) (a : (space c).M) (z : ℝ × E₀) : ℝ :=
  perelmanDensity N₀ z.1 (ℓ z.1) ((extChartAt (𝓡 n) a).symm z.2)

variable [ConnectedSpace M] (p : M) {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ}

/-- Combine the two lower tests before exponentiating. -/
theorem limit_heat_test (hl : WindowLimit c p σ ℓ)
    (a : (space c).M) {z : ℝ × E₀}
    (hz : z ∈ Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) a).target)
    (φ : ℝ × E₀ → ℝ) (hφ : ContDiffAt ℝ 2 φ z)
    (hm : IsLocalMin (fun w => chartLength c ℓ a w - φ w) z) :
    0 ≤ fderiv ℝ φ z (1,0) - chartLaplacian c a φ z + chartGradientSq c a φ z -
      chartScalar c a z + (N₀ : ℝ)/(2*z.1) := by
  obtain ⟨hj,ht⟩ := limit_tests c p hl a hz
  have h1 := (hj φ (hφ.of_le (by norm_num))).2 hm
  have h2 := ht φ hφ hm
  unfold chartHamiltonian at h1
  have he : ((N₀ : ℝ)/2 - chartLength c ℓ a z) / z.1 +
      2 * (chartLength c ℓ a z / (2 * z.1)) = (N₀ : ℝ) / (2 * z.1) := by ring
  linarith only [he,h1,h2]

/-- The upper-test convention has backward heat operator ∂τ − Δ + R. -/
theorem density_upper_test (hl : WindowLimit c p σ ℓ)
    (a : (space c).M) {z : ℝ × E₀}
    (hz : z ∈ Ioo (1/2 : ℝ) 2 ×ˢ (extChartAt (𝓡 n) a).target)
    (φ : ℝ × E₀ → ℝ) (hφ : ContDiffAt ℝ 2 φ z)
    (hm : IsLocalMax (fun w => chartWeight c ℓ a w - φ w) z) :
    fderiv ℝ φ z (1,0) - chartLaplacian c a φ z +
      chartScalar c a z * chartWeight c ℓ a z ≤ 0 := by
  let f := chartLength c ℓ a
  let A := fun i j => chartInvGramOnE (I := 𝓡 n) ((limit c).metric (-z.1)) a i j z.2
  let B := fun i j k => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := 𝓡 n) ((limit c).metric (-z.1)) a i j k z.2
  let d : E₀ := ∑ i : Fin N₀, ∑ j : Fin N₀, ∑ k : Fin N₀, (A i j * B i j k) • chartModelBasis E₀ k
  have htime : 0 < z.1 := lt_trans (by norm_num : (0:ℝ) < 1/2) hz.1.1
  have hD (P : (ℝ × E₀) →L[ℝ] ℝ) : P (1, d) = P (1, 0) +
      ∑ i : Fin N₀, ∑ j : Fin N₀, A i j * ∑ k : Fin N₀, B i j k * P (0, chartModelBasis E₀ k) := by
    have heq : ((1 : ℝ), d) = (1, (0 : E₀)) + (0, d) := by ext <;> simp
    rw [heq, map_add]
    change P (1, 0) + P ((ContinuousLinearMap.inr ℝ ℝ E₀) d) = _
    simp only [d, map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.inr_apply, Finset.mul_sum, mul_assoc]
  have hop (P : (ℝ × E₀) →L[ℝ] ℝ) (C : (ℝ × E₀) →L[ℝ] (ℝ × E₀) →L[ℝ] ℝ) :
      P (1, d) - (∑ i : Fin N₀, ∑ j : Fin N₀, A i j * C (0, chartModelBasis E₀ i) (0, chartModelBasis E₀ j)) =
        P (1, 0) - ∑ i : Fin N₀, ∑ j : Fin N₀, A i j *
          (C (0, chartModelBasis E₀ i) (0, chartModelBasis E₀ j) -
            ∑ k : Fin N₀, B i j k * P (0, chartModelBasis E₀ k)) := by
    rw [hD]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hquad (P : (ℝ × E₀) →L[ℝ] ℝ) :
      (∑ i : Fin N₀, ∑ j : Fin N₀, A i j * P (0, chartModelBasis E₀ i) * P (0, chartModelBasis E₀ j)) =
        ∑ i : Fin N₀, ∑ j : Fin N₀, A i j * P (0, chartModelBasis E₀ j) * P (0, chartModelBasis E₀ i) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hh := perelmanDensity_upper_test_of_conjugate_heat_lower_test N₀ f htime d
    (chartModelBasis E₀) A (chartScalar c a z)
    (fun psi hpsi hmin => ?_) φ hφ hm
  · rw [hop] at hh
    exact hh
  · rw [hop,hquad]
    exact limit_heat_test c p hl a hz psi hpsi hmin

end Backward
end AncientKRF
end
