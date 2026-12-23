import KRFRank.TransverseRicci
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.Expansion

/-! # An improved gradient trace estimate for two complex lines -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator
namespace AncientKRF.TwoPlanes
open Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1700000

variable {x : M} {e : Fin 4 → TangentSpace I x}

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
set_option backward.isDefEq.respectTransparency false

theorem Adapted.nabla_norm (he : Adapted g J x e) (hd : Module.finrank ℝ E = 4) :
    FiberMetric.normSq0S g x 3 (metricNabla0S g (metricRicci g) x) =
      ∑ i, ∑ j, ∑ k, (dRic g x (e i) (e j) (e k))^2 := by
  obtain ⟨f,rfl⟩ := he.basis hd
  rw [normSq0S_identity_eq_sum_sq g x 3 f (metricInverseInBasis_of_orthonormal g f he.orth),
    sum_fin_three_eq_nested_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [component0S_apply,dRic]
  congr 2
  funext m
  fin_cases m <;> rfl

omit [T2Space M] in
theorem Adapted.gradient_norm (he : Adapted g J x e) (hd : Module.finrank ℝ E = 4) :
    g.inner x (gradientFun g (metricScalarAt g) x) (gradientFun g (metricScalarAt g) x) =
      ∑ i, (mvfderiv (I := I) (metricScalarAt g) x (e i))^2 := by
  let v := gradientFun g (metricScalarAt g) x
  have h (i) : g.inner x (e i) v = mvfderiv (I := I) (metricScalarAt g) x (e i) :=
    (g.symm x _ _).trans (inner_gradientFun g (metricScalarAt g) x (e i))
  change g.inner x v v = _
  rw [he.inner hd,Fin.sum_univ_four]
  simp only [part,h,sq]
  ring

theorem VanishingMixed.gradient_le (h : VanishingMixed g x e)
    (he : Adapted g J x e) (hd : Module.finrank ℝ E = 4) :
    g.inner x (gradientFun g (metricScalarAt g) x) (gradientFun g (metricScalarAt g) x) ≤
      2 * FiberMetric.normSq0S g x 3 (metricNabla0S g (metricRicci g) x) := by
  rw [he.gradient_norm hd,he.nabla_norm hd,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (h.trace_le he hd i).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
  exact Finset.single_le_sum (f := fun k => (dRic g x (e i) (e j) (e k))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

end AncientKRF.TwoPlanes
end
