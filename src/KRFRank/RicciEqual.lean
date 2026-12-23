import KRFRank.RicciMaxHessian
import KRFRank.ScalarHessian
import KRFRank.RicciDefect

/-! # The two eigenvalues agree at a maximum under positive orthogonal bisectional curvature -/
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
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1000000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
variable {e : Fin 4 → TangentSpace I x}

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] {c : ℝ}

theorem Adapted.ricci_max_inequality (he : Adapted g J x e) (hk : IsKahler g J)
    (hd : Module.finrank ℝ E = 4) (hc : RiemannianMetricComplete g)
    (hm : ricciTensor g x (e 0) (e 0) = c)
    (hb : ∀ y : M, ∀ z, g.inner y z z = 1 → ricciTensor g y z z ≤ c) :
    (hessianScalar g x (vec2 (e 0) (e 0)) + hessianScalar g x (vec2 (e 1) (e 1)))/2 +
      2 * (c - ricciTensor g x (e 2) (e 2)) *
        bisec (paperRm g x) (J x) (e 0) (e 2) ≤ 0 := by
  have h₀ : g.inner x (e 0) (e 0) = 1 := by simp [he.orth]
  have h₁ : g.inner x (e 1) (e 1) = 1 := by simp [he.orth]
  have h₂ : ricciTensor g x (e 1) (e 1) = c := by rw [he.first,hk.ricci_J_diag,hm]
  have h₃ := he.max_defect hk hd hm (hb x) (e 0) h₀ hm
  have h₄ := he.max_defect hk hd hm (hb x) (e 1) h₁ h₂
  rw [show bisec (paperRm g x) (J x) (e 1) (e 2) =
      bisec (paperRm g x) (J x) (e 0) (e 2) by rw [he.first,(hk.identities x).b_J]] at h₄
  have ht : (∑ i, metricNabla2Ric g x (vec4 (e i) (e i) (e 0) (e 0))) ≤ 0 :=
    Finset.sum_nonpos fun i _ => ricci_max_hessian hk hc h₀ hm hb (e i)
  simp_rw [ricci_hessian hk hc,← he.first] at ht
  rw [Finset.sum_add_distrib,he.trace_derivative hd,he.trace_derivative hd] at ht
  linarith only [h₃,h₄,ht]

theorem Adapted.ricci_equal (he : Adapted g J x e) (hk : IsKahler g J)
    (hd : Module.finrank ℝ E = 4) (hc : RiemannianMetricComplete g)
    (hm : ricciTensor g x (e 0) (e 0) = c)
    (hb : ∀ y : M, ∀ z, g.inner y z z = 1 → ricciTensor g y z z ≤ c)
    (hz : ∀ y, gradientFun g (metricScalarAt g) y = 0)
    (hp : 0 < bisec (paperRm g x) (J x) (e 0) (e 2)) :
    ricciTensor g x (e 2) (e 2) = c := by
  have h := he.ricci_max_inequality hk hd hc hm hb
  rw [scalar_hess_zero hz,scalar_hess_zero hz,add_zero,zero_div,zero_add] at h
  have h₁ := nonpos_of_mul_nonpos_left h hp
  have h₂ := hb x (e 2) (by simp [he.orth])
  linarith only [h₁,h₂]

end AncientKRF.TwoPlanes
end
