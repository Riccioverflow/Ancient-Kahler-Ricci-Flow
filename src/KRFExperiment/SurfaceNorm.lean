import KRFExperiment.SpaceForm

/-! # Real contractions on an actual surface -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF

def fourSlots : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 4 → Fin 2) where
  toFun q := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  invFun m := (m 0, m 1, m 2, m 3)
  left_inv _ := rfl
  right_inv m := by funext i; fin_cases i <;> rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

theorem surface_norm (dim : Module.finrank ℝ E = 2)
    {g : SmoothRiemannianMetric I M} {x : M} {k : ℝ} (hs : SurfaceCurvatureAt g x k) :
    metricScalarAt g x = 2*k ∧ rmNorm g x = 2*|k| := by
  unfold SurfaceCurvatureAt at hs
  have hb := exists_orthonormal_basis g x
  have dim' : Module.finrank ℝ (TangentSpace I x) = 2 := dim
  rw [dim'] at hb
  obtain ⟨b,hb⟩ := hb
  let a := finCongr dim
  have orth (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (b (a i)) (b (a j)) = if i = j then 1 else 0 := by
    simp only [hb, a.injective.eq_iff]
  constructor
  · rw [← mixedTrace_metric g x (b ∘ a) (b ∘ a) orth orth]
    have move (u : TangentSpace I x) :=
      a.sum_comp (fun j => paperRm g x u (b j) u (b j))
    unfold mixedTrace
    simp only [Function.comp_apply]
    simp_rw [move]
    rw [a.sum_comp (fun i => ∑ j, paperRm g x (b i) (b j) (b i) (b j))]
    norm_num [Fin.sum_univ_two, hs, hb]
    ring
  · have comp (q : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
        (metricRm04At g x (fun i => b (fourSlots q i)))^2 =
          (paperRm g x (b q.1) (b q.2.1) (b q.2.2.1) (b q.2.2.2))^2 := by
      have eq : (fun i => b (fourSlots q i)) =
          vec4 (I := I) (b q.1) (b q.2.1) (b q.2.2.1) (b q.2.2.2) := by
        funext i
        fin_cases i <;> rfl
      rw [eq, paperRm, neg_sq]
      rfl
    have hnorm : FiberMetric.normSq0S g x 4 (metricRm04At g x) = (2*|k|)^2 := by
      rw [normSq0S_identity_eq_sum_sq (I := I) g x 4 b
        (metricInverseInBasis_identity_of_orthonormal g b hb)]
      simp only [TensorField.Coordinates.component0S_apply]
      rw [← fourSlots.sum_comp (fun m => (metricRm04At g x (fun i => b (m i)))^2)]
      simp only [comp, Fintype.sum_prod_type]
      norm_num [Fin.sum_univ_two, hs, hb, mul_pow, sq_abs]
      ring
    rw [rmNorm, hnorm, Real.sqrt_sq (by positivity)]

end AncientKRF
end
