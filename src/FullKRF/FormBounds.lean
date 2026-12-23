import FullKRF.ComplexBounds

/-! # The model-norm estimate for the Kähler form -/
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



/-- The first bound in the proof of Lemma 3.8. The two vectors have
length at most one for the model metric, in comparison coordinates. -/
theorem kahler_pair (k : IsKahler h J')
    (he : ∀ z : C.U, C.complexSq J J' z + C.errorSq z ≤ ε^2)
    (hε : (Module.finrank ℝ E : ℝ) * ε ≤ 1/2)
    (z : C.U) (v w : TangentSpace I z) (hv : C.pulled.inner z v v ≤ 1)
    (hw : C.pulled.inner z w w ≤ 1) :
    |h.inner (C.φ z).val (J' (C.φ z).val (mfderiv I I' C.φ z v)) (mfderiv I I' C.φ z w) -
      g.inner z.val (J z.val v) w| ≤ 4*((Module.finrank ℝ E : ℝ)+1)*ε := by
  let L : TangentJ I' C.V := fun z => J' z.val
  let T := Descent.cross C.φ L z
  have hm (z : C.U) : C.errorSq z ≤ ε^2 :=
    (le_add_of_nonneg_left (C.complexSq_nonneg J J' z)).trans (he z)
  have hc := (le_add_of_nonneg_right (C.errorSq_nonneg z)).trans (he z)
  have short (u : TangentSpace I z) (hu : C.pulled.inner z u u ≤ 1) :
      C.reference.inner z u u ≤ 4 :=
    (C.bilipschitz hm hε z u).2.trans (by linarith only [hu])
  have tv : C.pulled.inner z (T v) (T v) ≤ 1 := by
    change C.pulled.inner z (Descent.cross C.φ L z v) (Descent.cross C.φ L z v) ≤ 1
    rw [pulled,pullbackMetricCross_inner,Descent.cross_apply,
      SmoothRiemannianMetric.restrictOpen_inner]
    exact le_trans (k.orthogonal (C.φ z).val (mfderiv I I' C.φ z v) (mfderiv I I' C.φ z v)).le hv
  have sq (u : TangentSpace I z) (hu : C.pulled.inner z u u ≤ 1) :
      Real.sqrt (C.reference.inner z u u) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact short u hu⟩
  have hp := C.positive
  have ha : |C.pulled.inner z (T v) w - C.reference.inner z (T v) w| ≤ ε * 2 * 2 := by
    apply (metricDifference_abs_le C.pulled C.reference C.reference z (T v) w).trans
    exact mul_le_mul (mul_le_mul (C.derivative hm z 0 (Nat.zero_le _))
      (sq _ tv) (Real.sqrt_nonneg _) hp.le) (sq _ hw) (Real.sqrt_nonneg _) (by positivity)
  have hb := C.complex_pair z hc v w (short _ hv) (short _ hw)
  let A : TangentJ I C.U := fun z => J z.val
  change |C.reference.inner z (T v - A z v) w| ≤ _ at hb
  rw [map_sub,sub_apply] at hb
  have hd : C.pulled.inner z (T v) w =
      h.inner (C.φ z).val (J' (C.φ z).val (mfderiv I I' C.φ z v)) (mfderiv I I' C.φ z w) := by
    unfold T
    rw [pulled,pullbackMetricCross_inner,Descent.cross_apply]
    rfl
  rw [← hd]
  change |C.pulled.inner z (T v) w - C.reference.inner z (A z v) w| ≤ _
  apply (abs_sub_le _ (C.reference.inner z (T v) w) _).trans
  exact (add_le_add ha hb).trans_eq (by ring)

end PointedComparison

end Paper
end AncientKRF
end
