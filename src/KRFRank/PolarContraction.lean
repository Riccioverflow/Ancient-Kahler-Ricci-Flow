import KRFRank.Contraction

/-! # Contraction of the curvature reaction with two arbitrary complex lines -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1800000


variable [SigmaCompactSpace M]

omit [BoundarylessManifold I M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem polar_combination (g : SmoothRiemannianMetric I M) (p : M)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ (TangentSpace I p))
    (hb : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (x u y v : TangentSpace I p) :
    curvatureQuadraticCombination g (metricRm04 g) p (vec4 x u y v) =
    ∑ f, ∑ e, (paperRm g p x (b e) u (b f) * paperRm g p y (b e) v (b f) -
      paperRm g p x (b e) u (b f) * paperRm g p v (b e) y (b f) +
      (paperRm g p x (b e) y (b f) * paperRm g p u (b e) v (b f) -
       paperRm g p x (b e) v (b f) * paperRm g p u (b e) y (b f))) := by
  simp only [curvatureQuadraticCombination, ContMDiffSection.coe_add, ContMDiffSection.coe_sub,
    Pi.add_apply, Pi.sub_apply, add_apply, TensorField.Tensor0SSpace.sub_apply]
  rw [pairing g p b hb curvatureQuadraticPairingPermutationZeroOneTwoThree
    (vec4 x u y v) x u y v (by intros e f; funext j; fin_cases j <;> rfl)
    (by intros e f; funext j; fin_cases j <;> rfl)]
  rw [pairing g p b hb curvatureQuadraticPairingPermutationZeroOneThreeTwo
    (vec4 x u y v) x u v y (by intros e f; funext j; fin_cases j <;> rfl)
    (by intros e f; funext j; fin_cases j <;> rfl)]
  rw [pairing g p b hb curvatureQuadraticPairingPermutationZeroTwoOneThree
    (vec4 x u y v) x y u v (by intros e f; funext j; fin_cases j <;> rfl)
    (by intros e f; funext j; fin_cases j <;> rfl)]
  rw [pairing g p b hb curvatureQuadraticPairingPermutationZeroThreeOneTwo
    (vec4 x u y v) x v u y (by intros e f; funext j; fin_cases j <;> rfl)
    (by intros e f; funext j; fin_cases j <;> rfl)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

end AncientKRF.Sectional
end
