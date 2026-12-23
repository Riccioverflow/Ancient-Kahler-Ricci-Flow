import FullKRF.PointedBounds
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Metric.TensorInner.OrthonormalBasis
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence

/-! # Controlling the complex structure from Definition 3.7 -/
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



open DifferentialGeometry.Geometry.Metric.Coordinates

omit [FiniteDimensional ℝ D] [T2Space N] in
theorem complex_pair (z : C.U) (he : C.complexSq J J' z ≤ ε^2)
    (v w : TangentSpace I z) (hv : C.reference.inner z v v ≤ 4)
    (hw : C.reference.inner z w w ≤ 4) :
    |C.reference.inner z (C.complexDiff J J' z v) w| ≤
      (Module.finrank ℝ E : ℝ) * (4*ε) := by
  let B := smoothOrthoFrameBasis C.reference z
  let T := C.complexDiff J J' z
  let d := Module.finrank ℝ E
  let u := C.reference.inner z
  have hon : ∀ i j : Fin d, u (B i) (B j) = if i = j then 1 else 0 := by
    intro i j
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    unfold B
    rw [smoothOrthoFrameBasis_apply,smoothOrthoFrameBasis_apply]
    exact smoothOrthoFrame_orthonormal_at_center C.reference z i j
  have hv' : Real.sqrt (u v v) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact hv⟩
  have hw' : Real.sqrt (u w w) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact hw⟩
  have hvb (i : Fin d) : |B.repr v i| ≤ 2 := by
    rw [Metric.basis_repr_eq_inner_of_orthonormal C.reference B hon]
    apply (abs_inner_le_sqrt_mul_sqrt C.reference z v (B i)).trans
    rw [show C.reference.inner z (B i) (B i) = 1 by simpa using hon i i, Real.sqrt_one, mul_one]
    exact hv'
  have hsq (i : Fin d) : u (T (B i)) (T (B i)) ≤ ε^2 := by
    have hn (j : Fin d) (_ : j ∈ Finset.univ) : 0 ≤ u (T (B j)) (T (B j)) := by
      by_cases hzero : T (B j) = 0
      · rw [hzero,map_zero]
      exact (C.reference.pos z _ hzero).le
    exact (Finset.single_le_sum hn (Finset.mem_univ i)).trans he
  have huw (i : Fin d) : |u w (T (B i))| ≤ 2 * ε := by
    apply (abs_inner_le_sqrt_mul_sqrt C.reference z w (T (B i))).trans
    exact mul_le_mul hw' (Real.sqrt_le_iff.mpr ⟨C.positive.le,hsq i⟩)
      (Real.sqrt_nonneg _) (by norm_num)
  rw [C.reference.symm]
  change |u w (T v)| ≤ (d:ℝ) * (4*ε)
  conv_lhs => rw [← B.sum_repr v,map_sum,map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin d, 4*ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,map_smul,smul_eq_mul,abs_mul]
      exact (mul_le_mul (hvb i) (huw i) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    _ = _ := by simp

end PointedComparison

end Paper
end AncientKRF
end
