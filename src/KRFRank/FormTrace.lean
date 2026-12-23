import KRFRank.ScalarHessian
import KRFRank.RicciComponents
import KRFRank.FormBochner

/-! # Tracing the second derivative of a constant-trace form -/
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

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)


open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
local notation "Fn" => C^∞⟮I,M;ℝ⟯


variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2} {c d : ℝ}

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {ρ : Fin (Module.finrank ℝ E) → ℝ}

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem form_trace_second (ht : ∀ y, metricTracePair0SAt g (B y) = c)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (v : TangentSpace I x) :
    ∑ i, metricNabla0S g (metricNabla0S g B) x (vec4 v v (e i) (e i)) = 0 := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  have hi := metricInverseInBasis_identity_of_orthonormal g e he
  have h := hessian_metricTrace_eq_sum_secondCovariantDerivative (metricCov g)
    (metricCov_smooth g) g (leviCivitaConnection_isMetricCompatible g) B e _ hi v v
  let tr := fun y => metricTracePair0SAt g (B y)
  have hz : ∀ y w, mvfderiv (I := I) tr y w = 0 := by
    rw [show tr = fun _ => c from funext ht]
    intro y w
    rw [mvfderiv_const,zero_apply]
  have h' : 0 = ∑ i, ∑ j, identityInvMetric i j *
      metricNabla0S g (metricNabla0S g B) x (vec4 v v (e i) (e j)) :=
    (hess_zero g tr (trace02_smooth g B) hz x v).symm.trans h
  simpa [identityInvMetric,diagonalInvMetric,ite_mul] using h'.symm

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
theorem rough_form_diag (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (D : Tensor0SSpace 4 I x) (v : TangentSpace I x) :
    roughLap0STensor g D (vec2 v v) = ∑ i, D (vec4 (e i) (e i) v v) := by
  rw [roughLap0STensor_apply,← metricTraceFirstTwo0STensor_apply,orth_trace_slots he]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : metricTraceInput (I := I) (e i) (e i) (vec2 v v) = vec4 (I := I) (e i) (e i) v v :=
    by funext j; fin_cases j <;> rfl
  rw [h]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
theorem form_inner_diag (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hr : ∀ i z, B x (vec2 (e i) z) = ρ i * g.inner x (e i) z)
    (D : Tensor0SSpace 2 I x) :
    inner0S g x 2 D (B x) = ∑ i, D (vec2 (e i) (e i)) * ρ i := by
  rw [orth_tensor02 (f := e) he]
  simp [hr,he,mul_ite]

end AncientKRF.TwoPlanes
end
