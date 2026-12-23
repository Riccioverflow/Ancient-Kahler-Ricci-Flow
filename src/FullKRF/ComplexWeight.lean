import FullKRF.ComplexBounds

/-! # Complex structure error on vectors of arbitrary length -/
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
theorem complex_weighted (z : C.U) (he : C.complexSq J J' z ≤ ε^2)
    (v w : TangentSpace I z) :
    |C.reference.inner z (C.complexDiff J J' z v) w| ≤
      (Module.finrank ℝ E : ℝ) * (Real.sqrt (C.reference.inner z v v) * Real.sqrt (C.reference.inner z w w) * ε) := by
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
  have hvb (i : Fin d) : |B.repr v i| ≤ Real.sqrt (u v v) := by
    rw [Metric.basis_repr_eq_inner_of_orthonormal C.reference B hon]
    apply (abs_inner_le_sqrt_mul_sqrt C.reference z v (B i)).trans
    rw [show C.reference.inner z (B i) (B i) = 1 by simpa using hon i i, Real.sqrt_one, mul_one]
  have hsq (i : Fin d) : u (T (B i)) (T (B i)) ≤ ε^2 := by
    have hn (j : Fin d) (_ : j ∈ Finset.univ) : 0 ≤ u (T (B j)) (T (B j)) := by
      by_cases hzero : T (B j) = 0
      · rw [hzero,map_zero]
      exact (C.reference.pos z _ hzero).le
    exact (Finset.single_le_sum hn (Finset.mem_univ i)).trans he
  have huw (i : Fin d) : |u w (T (B i))| ≤ Real.sqrt (u w w) * ε := by
    apply (abs_inner_le_sqrt_mul_sqrt C.reference z w (T (B i))).trans
    exact mul_le_mul le_rfl (Real.sqrt_le_iff.mpr ⟨C.positive.le,hsq i⟩)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [C.reference.symm z (C.complexDiff J J' z v) w]
  change |u w (T v)| ≤ (d:ℝ) * (Real.sqrt (u v v) * Real.sqrt (u w w) * ε)
  conv_lhs => rw [← B.sum_repr v,map_sum,map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin d, Real.sqrt (u v v) * Real.sqrt (u w w) * ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,map_smul,smul_eq_mul,abs_mul]
      exact (mul_le_mul (hvb i) (huw i) (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)
    _ = _ := by simp


omit [FiniteDimensional ℝ D] [T2Space N] in
theorem complex_weight (z : C.U) (he : C.complexSq J J' z ≤ ε^2)
    (v : TangentSpace I z) :
    let w := C.complexDiff J J' z v
    C.reference.inner z w w ≤ ((Module.finrank ℝ E : ℝ) * ε)^2 * C.reference.inner z v v := by
  let w := C.complexDiff J J' z v
  let a := C.reference.inner z w w
  let b := C.reference.inner z v v
  let r := (Module.finrank ℝ E : ℝ) * ε
  have ha : 0 ≤ a := metric_inner_self_nonneg _ _ _
  have hb : 0 ≤ b := metric_inner_self_nonneg _ _ _
  change a ≤ r^2 * b
  have h : a ≤ (r * Real.sqrt b) * Real.sqrt a :=
    (le_abs_self _).trans ((C.complex_weighted z he v w).trans_eq (by unfold a b w r; ring))
  by_cases hz : a = 0
  · rw [hz]; exact mul_nonneg (sq_nonneg _) hb
  have hc : Real.sqrt a ≤ r * Real.sqrt b :=
    le_of_mul_le_mul_right ((Real.mul_self_sqrt ha).trans_le h)
      (Real.sqrt_pos.mpr (lt_of_le_of_ne ha (Ne.symm hz)))
  simpa only [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb] using
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2

end PointedComparison
end Paper
end AncientKRF
end
