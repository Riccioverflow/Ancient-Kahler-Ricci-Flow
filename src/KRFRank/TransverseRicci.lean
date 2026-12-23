import KRFRank.MixedBianchi
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # The transverse Ricci derivatives and the trace estimate with constant two -/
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

def dRic (g : SmoothRiemannianMetric I M) (x : M) (a z w : TangentSpace I x) :=
  metricNabla0S g (metricRicci g) x (vec3 a z w)

theorem Adapted.dRic_trace (he : Adapted g J x e) (hd : Module.finrank ℝ E = 4)
    (a b c : TangentSpace I x) :
    dRic g x a b c = ∑ i, dRm g x a (e i) b c (e i) := by
  obtain ⟨f,rfl⟩ := he.basis hd
  have hi := metricInverseInBasis_of_orthonormal g f he.orth
  have h := (Curvature.Metric.levi_civita_bianchi_trace_identities g f _ hi).2.2 a b c
  simp only [dRic,dRm_eq_vec]
  simp [identityInvMetric,diagonalInvMetric,ite_mul] at h
  exact h

theorem Adapted.dScalar_trace (he : Adapted g J x e) (hd : Module.finrank ℝ E = 4)
    (a : TangentSpace I x) :
    mvfderiv (I := I) (metricScalarAt g) x a = ∑ i, dRic g x a (e i) (e i) := by
  obtain ⟨f,rfl⟩ := he.basis hd
  have hi := metricInverseInBasis_of_orthonormal g f he.orth
  have h := Curvature.Metric.scalar_curvature_differential_eq_ricci_trace g f _ hi a
  simp [identityInvMetric,diagonalInvMetric,ite_mul] at h
  exact h

theorem VanishingMixed.dRic_transverse (h : VanishingMixed g x e)
    (he : Adapted g J x e) (hd : Module.finrank ℝ E = 4)
    {i j : Fin 4} (hij : firstPlane i ≠ firstPlane j)
    (w : TangentSpace I x) : dRic g x (e i) (e j) w = 0 := by
  rw [he.dRic_trace hd]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [dRm_skew,h.transverse he hij,neg_zero]

theorem VanishingMixed.trace_le (h : VanishingMixed g x e)
    (he : Adapted g J x e) (hd : Module.finrank ℝ E = 4) (i : Fin 4) :
    (mvfderiv (I := I) (metricScalarAt g) x (e i))^2 ≤
      2 * ∑ j, (dRic g x (e i) (e j) (e j))^2 := by
  rw [he.dScalar_trace hd,Fin.sum_univ_four,Fin.sum_univ_four]
  cases hi : firstPlane i
  · have h₁ : firstPlane i ≠ firstPlane 0 := by rw [hi]; decide
    have h₂ : firstPlane i ≠ firstPlane 1 := by rw [hi]; decide
    rw [h.dRic_transverse he hd h₁,h.dRic_transverse he hd h₂]
    nlinarith only [sq_nonneg (dRic g x (e i) (e 2) (e 2) - dRic g x (e i) (e 3) (e 3))]
  · have h₁ : firstPlane i ≠ firstPlane 2 := by rw [hi]; decide
    have h₂ : firstPlane i ≠ firstPlane 3 := by rw [hi]; decide
    rw [h.dRic_transverse he hd h₁,h.dRic_transverse he hd h₂]
    nlinarith only [sq_nonneg (dRic g x (e i) (e 0) (e 0) - dRic g x (e i) (e 1) (e 1))]

end AncientKRF.TwoPlanes
end
