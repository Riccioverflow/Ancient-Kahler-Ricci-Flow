import FullKRF.JetCommutator

/-! # The order one and two curvature reactions with bounded curvature and second derivative -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic (towerReactionSum)
namespace AncientKRF
namespace Paper
namespace Frequency

set_option maxHeartbeats 1850000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable [I.Boundaryless]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]
variable [T2Space M] [BoundarylessManifold I M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}


section Algebra
variable {X : Type*} (w : ℕ → ℝ → X → ℝ) (c : ℝ) (t : ℝ) (x : X) {K : ℝ}

theorem first_reaction (h₁ : 0 ≤ w 1 t x) (h₀ : Real.sqrt (w 0 t x) ≤ K) :
    towerReactionSum w c 1 t x ≤ 2 * |c| * K * w 1 t x := by
  simp only [towerReactionSum,Finset.sum_range_succ,Finset.sum_range_zero,Nat.sub_zero,
    Nat.sub_self,zero_add]
  calc
    _ = 2 * c * Real.sqrt (w 0 t x) * w 1 t x := by
      linear_combination 2 * c * Real.sqrt (w 0 t x) * Real.sq_sqrt h₁
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ h₁
      exact mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self c) (by norm_num))
        h₀ (Real.sqrt_nonneg _) (by positivity)

theorem second_reaction (h₁ : 0 ≤ w 1 t x) (h₂ : 0 ≤ w 2 t x)
    (h₀ : Real.sqrt (w 0 t x) ≤ K) (hk : Real.sqrt (w 2 t x) ≤ K) :
    towerReactionSum w c 2 t x ≤ 2 * |c| * K * (w 1 t x + w 2 t x) := by
  simp only [towerReactionSum,Finset.sum_range_succ,Finset.sum_range_zero,Nat.sub_zero,
    Nat.sub_self,zero_add,show 2 - 1 = (1:ℕ) from rfl]
  calc
    _ = c * Real.sqrt (w 2 t x) * w 1 t x + 2*c * Real.sqrt (w 0 t x) * w 2 t x := by
      linear_combination c * Real.sqrt (w 2 t x) * Real.sq_sqrt h₁ +
        2*c * Real.sqrt (w 0 t x) * Real.sq_sqrt h₂
    _ ≤ _ := by
      rw [mul_add]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ h₁
        exact mul_le_mul (by linarith [le_abs_self c,abs_nonneg c])
          hk (Real.sqrt_nonneg _) (by positivity)
      apply mul_le_mul_of_nonneg_right _ h₂
      exact mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self c) (by norm_num))
        h₀ (Real.sqrt_nonneg _) (by positivity)
end Algebra

end Frequency

end Paper
end AncientKRF
end
