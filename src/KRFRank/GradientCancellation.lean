import KRFRank.GradientTrace

/-! # Exact cancellation of the gradient terms in the product of the Ricci eigenvalues -/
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


def partner : Fin 4 → Fin 4 := ![1,0,3,2]

private theorem partner_other {i j : Fin 4} (h : j ≠ partner i) (hu : j ≠ i) :
    firstPlane j ≠ firstPlane i := by
  exact (show ∀ i j, j ≠ partner i → j ≠ i → firstPlane j ≠ firstPlane i by decide) i j h hu

theorem VanishingMixed.other (h : VanishingMixed g x e) (he : Adapted g J x e)
    {i j : Fin 4} (hj : j ≠ partner i) (a z w : TangentSpace I x) :
    dRm g x a (e j) (e i) z w = 0 := by
  by_cases ha : j = i
  · subst j
    linarith only [dRm_skew g x a (e i) (e i) z w]
  exact h.separate he (partner_other hj ha) _ _ _

theorem VanishingMixed.single (h : VanishingMixed g x e) (he : Adapted g J x e)
    (hd : Module.finrank ℝ E = 4) (a : TangentSpace I x) (i : Fin 4) (w : TangentSpace I x) :
    dRic g x a (e i) w = dRm g x a (e (partner i)) (e i) w (e (partner i)) := by
  rw [he.dRic_trace hd,Finset.sum_eq_single (partner i)]
  · intro j _ hj
    exact h.other he hj _ _ _
  simp

theorem VanishingMixed.diagonal (h : VanishingMixed g x e) (he : Adapted g J x e)
    (hd : Module.finrank ℝ E = 4) (a : TangentSpace I x) (i j : Fin 4) (hij : i ≠ j) :
    dRic g x a (e i) (e j) = 0 := by
  have heq : j ≠ partner (partner i) := by
    rw [show partner (partner i) = i from (show ∀ i, partner (partner i) = i by decide) i]
    exact Ne.symm hij
  rw [h.single he hd,dRm_pair,h.other he heq]

theorem VanishingMixed.partner_eq (h : VanishingMixed g x e) (he : Adapted g J x e)
    (hd : Module.finrank ℝ E = 4) (a : TangentSpace I x) (i : Fin 4) :
    dRic g x a (e (partner i)) (e (partner i)) = dRic g x a (e i) (e i) := by
  have hi : ∀ j, partner (partner j) = j := by decide
  rw [h.single he hd,h.single he hd,hi,dRm_pair]

theorem VanishingMixed.trace_eq (h : VanishingMixed g x e)
    (he : Adapted g J x e) (hd : Module.finrank ℝ E = 4) (i : Fin 4) :
    (mvfderiv (I := I) (metricScalarAt g) x (e i))^2 =
      2 * ∑ j, (dRic g x (e i) (e j) (e j))^2 := by
  rw [he.dScalar_trace hd,Fin.sum_univ_four,Fin.sum_univ_four]
  cases hi : firstPlane i
  · have h₁ : firstPlane i ≠ firstPlane 0 := by rw [hi]; decide
    have h₂ : firstPlane i ≠ firstPlane 1 := by rw [hi]; decide
    have hp : dRic g x (e i) (e 3) (e 3) = dRic g x (e i) (e 2) (e 2) :=
      h.partner_eq he hd _ 2
    rw [h.dRic_transverse he hd h₁,h.dRic_transverse he hd h₂,hp]
    ring
  · have h₁ : firstPlane i ≠ firstPlane 2 := by rw [hi]; decide
    have h₂ : firstPlane i ≠ firstPlane 3 := by rw [hi]; decide
    have hp : dRic g x (e i) (e 1) (e 1) = dRic g x (e i) (e 0) (e 0) :=
      h.partner_eq he hd _ 0
    rw [h.dRic_transverse he hd h₁,h.dRic_transverse he hd h₂,hp]
    ring

theorem VanishingMixed.gradient_eq (h : VanishingMixed g x e)
    (he : Adapted g J x e) (hd : Module.finrank ℝ E = 4) :
    g.inner x (gradientFun g (metricScalarAt g) x) (gradientFun g (metricScalarAt g) x) =
      2 * FiberMetric.normSq0S g x 3 (metricNabla0S g (metricRicci g) x) := by
  rw [he.gradient_norm hd,he.nabla_norm hd,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.trace_eq he hd]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · intro k _ hk
    rw [h.diagonal he hd _ _ _ (Ne.symm hk)]
    norm_num
  simp

end AncientKRF.TwoPlanes
end
