import KRFExperiment.Flow

/-! # The reverse trace estimate for the unscaled solution -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- The trace estimate needs neither a complex structure nor a sign condition. -/
theorem scalar_le_norm (g : SmoothRiemannianMetric I M) (x : M) :
    metricScalarAt g x ≤ (Module.finrank ℝ E : ℝ)^2 * rmNorm g x := by
  let e := smoothOrthoFrameBasis g x
  have orth (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (e i) (e j) = if i = j then 1 else 0 := by
    simp only [e, smoothOrthoFrameBasis_apply]
    have : NeZero (Module.finrank ℝ E) :=
      ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  have comp (m : Fin 4 → Fin (Module.finrank ℝ E)) :
      |metricRm04At g x (fun p => e (m p))| ≤ rmNorm g x := by
    unfold rmNorm
    rw [normSq0S_identity_eq_sum_sq (I := I) g x 4 e
      (metricInverseInBasis_identity_of_orthonormal g e orth)]
    simp only [TensorField.Coordinates.component0S_apply]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum
      (f := fun p : Fin 4 → Fin (Module.finrank ℝ E) =>
        (metricRm04At g x (fun q => e (p q)))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ m))
  rw [← mixedTrace_metric g x e e orth orth]
  unfold mixedTrace
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), ∑ _j : Fin (Module.finrank ℝ E), rmNorm g x := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have q := comp ![i, j, i, j]
      have eq : (fun p => e (![i, j, i, j] p)) = vec4 (I := I) (e i) (e j) (e i) (e j) := by
        funext p
        fin_cases p <;> rfl
      rw [eq] at q
      exact (neg_le_abs _).trans q
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

end AncientKRF
end
