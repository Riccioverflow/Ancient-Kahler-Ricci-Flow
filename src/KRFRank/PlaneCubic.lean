import KRFRank.PlaneDensity
import DifferentialGeometry.Geometry.Metric.Family.Curvature

/-! # The cubic term in the Ricci norm evolution on the split curvature tensor -/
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
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1700000

variable {x : M} {e : Fin 4 → TangentSpace I x}

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry.Geometry.Metric.Family

def cubic (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  -inner0S g x 4 (metricRm04At g x) (tensor02Product (metricRicciAt g x) (metricRicciAt g x))

theorem ProductAt.cubic_sum (h : ProductAt g J x e) (hd : Module.finrank ℝ E = 4) :
    cubic g x =
      ∑ i, ∑ j, paperRm g x (e i) (e j) (e i) (e j) *
        eigen g J x e i * eigen g J x e j := by
  obtain ⟨f,rfl⟩ := h.toAdapted.basis hd
  have hinv := metricInverseInBasis_of_orthonormal g f h.orth
  rw [cubic,inner0S_eq_coord g x 4 f _ hinv,coordInner0S_tensor02Product_eq_sum]
  have hc (i j : Fin 4) :
      (∑ a, ∑ c, identityInvMetric i a * identityInvMetric j c *
        metricRicciAt g x (vec2 (f a) (f c))) = if i = j then eigen g J x f i else 0 := by
    simp [identityInvMetric,diagonalInvMetric,ite_mul,mul_ite,h.diagonal hd]
    split <;> simp_all only
  simp_rw [hc]
  simp [mul_ite,ite_mul,← Finset.sum_neg_distrib,paperRm,metricRm04StandardAt_apply]

theorem ProductAt.cubic_eq (h : ProductAt g J x e) (hd : Module.finrank ℝ E = 4) :
    cubic g x = 2 * (hol g J x (e 0)^3 + hol g J x (e 2)^3) := by
  rw [h.cubic_sum hd]
  norm_num [Fin.sum_univ_four,h.formula,area,h.orth,eigen,hol]
  ring

theorem ProductAt.reaction_identity (h : ProductAt g J x e) (hd : Module.finrank ℝ E = 4) :
    4 * metricScalarAt g x * normSq0S g x 2 (metricRicciAt g x) - 8 * cubic g x =
      metricScalarAt g x * density g x := by
  rw [h.cubic_eq hd,h.scalar hd,h.norm hd,h.density_eq hd]
  ring

end AncientKRF.TwoPlanes
end
