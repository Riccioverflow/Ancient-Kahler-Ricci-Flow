import KRFRank.Polarization
import KRFSplitting.RicciNull
import DifferentialGeometry.Geometry.Curvature.QuadraticTensor

/-! # Orthonormal contraction on an arbitrary plane
Uses the two metric traces of DifferentialGeometry.Geometry.Curvature.QuadraticTensor
directly, without extending the plane to an adapted basis.
-/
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
theorem pairing (g : SmoothRiemannianMetric I M) (p : M)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ (TangentSpace I p))
    (hb : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (σ : Equiv.Perm (Fin 8)) (v : Fin 4 → TangentSpace I p)
    (x y z w : TangentSpace I p)
    (ha : ∀ e f : TangentSpace I p,
      (metricTraceInput (I := I) e e (metricTraceInput (I := I) f f v) ∘ σ) ∘ Fin.castAdd 4 = vec4 x e y f)
    (hc : ∀ e f : TangentSpace I p,
      (metricTraceInput (I := I) e e (metricTraceInput (I := I) f f v) ∘ σ) ∘ Fin.natAdd 4 = vec4 z e w f) :
    curvatureQuadraticPairing g σ (metricRm04 g) (metricRm04 g) p v =
      ∑ f, ∑ e, paperRm g p x (b e) y (b f) * paperRm g p z (b e) w (b f) := by
  unfold curvatureQuadraticPairing
  rw [metricTraceFirstTwoField_apply_orthonormal_basis g b hb]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [metricTraceFirstTwoField_apply_orthonormal_basis g b hb]
  refine Finset.sum_congr rfl fun e _ => ?_
  change TensorField.Tensor0SSpace.eval
    ((tensor0SFieldProduct (∞ : WithTop ℕ∞) (metricRm04 g) (metricRm04 g) p).domDomCongr σ)
    (metricTraceInput (I := I) (b e) (b e) (metricTraceInput (I := I) (b f) (b f) v)) = _
  rw [TensorField.Tensor0SSpace.eval_domDomCongr,
    TensorNabla.Tensor0S.Algebra.tensor0SField_product_eval, ha, hc]
  simp only [paperRm, neg_mul_neg, metricRm04StandardAt_apply, metricRm04_apply]
  rfl

omit [BoundarylessManifold I M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem combination (g : SmoothRiemannianMetric I M) (p : M)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ (TangentSpace I p))
    (hb : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (x u : TangentSpace I p) :
    curvatureQuadraticCombination g (metricRm04 g) p (vec4 x u x u) =
    ∑ f, ∑ e, (paperRm g p x (b e) u (b f) * paperRm g p x (b e) u (b f) -
      paperRm g p x (b e) u (b f) * paperRm g p u (b e) x (b f) +
      (paperRm g p x (b e) x (b f) * paperRm g p u (b e) u (b f) -
       paperRm g p x (b e) u (b f) * paperRm g p u (b e) x (b f))) := by
  simp only [curvatureQuadraticCombination, ContMDiffSection.coe_add, ContMDiffSection.coe_sub,
    Pi.add_apply, Pi.sub_apply, add_apply, TensorField.Tensor0SSpace.sub_apply]
  rw [pairing g p b hb curvatureQuadraticPairingPermutationZeroOneTwoThree
    (vec4 x u x u) x u x u (by intros e f; funext j; fin_cases j <;> rfl)
    (by intros e f; funext j; fin_cases j <;> rfl)]
  rw [pairing g p b hb curvatureQuadraticPairingPermutationZeroOneThreeTwo
    (vec4 x u x u) x u u x (by intros e f; funext j; fin_cases j <;> rfl)
    (by intros e f; funext j; fin_cases j <;> rfl)]
  rw [pairing g p b hb curvatureQuadraticPairingPermutationZeroTwoOneThree
    (vec4 x u x u) x x u u (by intros e f; funext j; fin_cases j <;> rfl)
    (by intros e f; funext j; fin_cases j <;> rfl)]
  rw [pairing g p b hb curvatureQuadraticPairingPermutationZeroThreeOneTwo
    (vec4 x u x u) x u u x (by intros e f; funext j; fin_cases j <;> rfl)
    (by intros e f; funext j; fin_cases j <;> rfl)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

end AncientKRF.Sectional
end
