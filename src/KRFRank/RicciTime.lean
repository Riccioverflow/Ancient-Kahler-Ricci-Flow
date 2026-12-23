import KRFRank.HermitianContraction
import KRFRank.RicciHessian
import KRFRank.ScalarHessian

/-! # Ricci variation on a fixed complex line of an ancient Kähler solution -/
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

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
    {F : AncientFlow I M} {t : ℝ}

theorem trace_ricci_hessian (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (hb : BKAt g J x) (v : TangentSpace I x) :
    metricTraceFirstTwo0SAt g (metricNabla2Ric g x) (vec2 v v) =
      (hessianScalar g x (vec2 v v) + hessianScalar g x (vec2 (J x v) (J x v))) / 2 +
      2 * ricciTensor g x (ricciSharp g x v) v -
      2 * curvatureRicciContractionAt g x (vec2 v v) := by
  obtain ⟨f,hf⟩ := exists_orthonormal_basis g x
  have hi (i) : metricTraceInput (I := I) (f i) (f i) (vec2 v v) =
      vec4 (I := I) (f i) (f i) v v := by funext j; fin_cases j <;> rfl
  rw [← metricTraceFirstTwo0STensor_apply,orth_trace_slots (e := f) hf]
  simp_rw [hi,ricci_hessian hk hc]
  rw [Finset.sum_add_distrib,orth_trace_derivative (e := f) hf,
    orth_trace_derivative (e := f) hf,ricci_square_apply,ricci_square_apply,
    rmRicci_eq hk hb,rmRicci_eq hk hb,hermitian_square hk,hermitian_curvature_ricci hk hb]
  ring

theorem ricci_time (ht : t < 0) (hk : IsKahler (F.S.metric t) J)
    (hb : BKAt (F.S.metric t) J x) (v : TangentSpace I x) :
    HasDerivAt (fun s => ricciTensor (F.S.metric s) x v v)
      ((hessianScalar (F.S.metric t) x (vec2 v v) +
        hessianScalar (F.S.metric t) x (vec2 (J x v) (J x v))) / 2) t := by
  apply (PastGauge.ricci_fixed_deriv F.onPast t ht hk x hb v v).congr_deriv
  rw [lapRic,second_ricci_eq,trace_ricci_hessian hk (F.complete t ht.le) hb]
  ring

theorem ricci_time_zero (ht : t < 0) (hk : IsKahler (F.S.metric t) J)
    (hb : BKAt (F.S.metric t) J x)
    (hz : ∀ y, gradientFun (F.S.metric t) (F.S.scalar t) y = 0)
    (v : TangentSpace I x) :
    HasDerivAt (fun s => ricciTensor (F.S.metric s) x v v) 0 t := by
  apply (ricci_time (F := F) ht hk hb v).congr_deriv
  change ∀ y, gradientFun (F.S.metric t) (metricScalarAt (F.S.metric t)) y = 0 at hz
  rw [scalar_hess_zero hz,scalar_hess_zero hz]
  norm_num

end AncientKRF.TwoPlanes
end
