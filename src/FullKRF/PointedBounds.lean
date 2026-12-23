import FullKRF.PointedCloseness
import DifferentialGeometry.Geometry.Metric.Convergence.Bounds

/-! # Every term in the pointed comparison norm and the resulting quadratic bounds -/
noncomputable section
open Bundle Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF
namespace Paper
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ D H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I' N}
  {J : TangentJ I M} {J' : TangentJ I' N} {x : M} {y : N} {ε : ℝ}

namespace PointedComparison
variable (C : PointedComparison g x h y ε)

theorem sum_error (z : C.U) :
    C.errorSq z = ∑ i ∈ Finset.range (⌊ε⁻¹⌋₊ + 1),
      metricDerivNorm i C.pulled C.reference C.reference z ^ 2 := by
  rw [errorSq,Finset.sum_range_succ',add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold metricDerivNorm metricDiffCovDerivAt
  have hz : metricCovDeriv C.reference C.reference (i+1) z = 0 := by
    rw [metricCovDeriv_metric_eq_zero]
    rfl
  rw [hz,sub_zero]
  rfl

theorem derivative (he : ∀ z : C.U, C.errorSq z ≤ ε^2) (z : C.U)
    (i : ℕ) (hi : i ≤ ⌊ε⁻¹⌋₊) : metricDerivNorm i C.pulled C.reference C.reference z ≤ ε := by
  have h := he z
  rw [C.sum_error] at h
  have hh : metricDerivNorm i C.pulled C.reference C.reference z ^ 2 ≤ ε^2 :=
    (Finset.single_le_sum (f := fun k =>
      metricDerivNorm k C.pulled C.reference C.reference z ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans h
  exact le_of_sq_le_sq hh C.positive.le

theorem quadratic (he : ∀ z : C.U, C.errorSq z ≤ ε^2)
    (z : C.U) (v : TangentSpace I z) :
    |C.pulled.inner z v v - C.reference.inner z v v| ≤
      (Module.finrank ℝ E : ℝ) * ε * C.reference.inner z v v := by
  have h := Metric.quadClose_of_metricDerivNorm_zero C.reference C.pulled C.reference
    zero_lt_one (fun _ _ => by rw [one_mul]) z v
  rw [div_one] at h
  have hp : 0 ≤ C.reference.inner z v v := by
    by_cases hv : v = 0
    · rw [hv,map_zero]
    exact (C.reference.pos _ _ hv).le
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (C.derivative he z 0 (Nat.zero_le _)) (Nat.cast_nonneg _)) hp)

theorem bilipschitz (he : ∀ z : C.U, C.errorSq z ≤ ε^2)
    (hε : (Module.finrank ℝ E : ℝ) * ε ≤ 1/2)
    (z : C.U) (v : TangentSpace I z) :
    C.pulled.inner z v v ≤ 4 * C.reference.inner z v v ∧
    C.reference.inner z v v ≤ 4 * C.pulled.inner z v v := by
  have hp : 0 ≤ C.reference.inner z v v := by
    by_cases hv : v = 0
    · rw [hv,map_zero]
    exact (C.reference.pos _ _ hv).le
  have ha := abs_le.mp ((C.quadratic he z v).trans (mul_le_mul_of_nonneg_right hε hp))
  constructor <;> linarith only [ha.1,ha.2,hp]

end PointedComparison

end Paper
end AncientKRF
end
