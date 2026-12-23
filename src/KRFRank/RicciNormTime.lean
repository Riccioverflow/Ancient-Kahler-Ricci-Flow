import KRFRank.RicciNormFrame

/-! # Ricci norm variation in terms of the scalar Hessian -/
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
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open Set Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f : Module.Basis ι ℝ (TangentSpace I x)} {r : ι → ℝ}


def ricciHessian (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  inner0S g x 2 (metricRicciAt g x) (hessianScalar g x)

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] {F : AncientFlow I M} {t : ℝ}

theorem ricci_norm_time (ht : t < 0) (hk : IsKahler (F.S.metric t) J)
    (hb : BKAt (F.S.metric t) J x)
    (hf : ∀ i j, (F.S.metric t).inner x (f i) (f j) = if i = j then 1 else 0)
    (hr : ∀ i j, ricciTensor (F.S.metric t) x (f i) (f j) = if i = j then r i else 0) :
    HasDerivAt (fun s => ricciNorm F.S s x)
      (2 * ricciHessian (F.S.metric t) x + 4 * ∑ i, r i ^ 3) t := by
  apply (ricci_norm_deriv_frame (F := F) ht hk hb (f := f) hf hr).congr_deriv
  let A := hessianScalar (F.S.metric t) x
  have he : 2 * ricciHessian (F.S.metric t) x =
      (∑ i, r i * A (vec2 (f i) (f i))) + ∑ i, r i * A (vec2 (J x (f i)) (J x (f i))) := by
    rw [← ricci_inner (f := f) hf hr,← ricci_inner_rotate hk (f := f) hf hr,two_mul]
    rfl
  rw [he,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [lapRic,second_ricci_eq,trace_ricci_hessian hk (F.complete t ht.le) hb,
    ricci_diagonal_square (f := f) hf hr]
  unfold A
  ring

end AncientKRF.TwoPlanes
end
