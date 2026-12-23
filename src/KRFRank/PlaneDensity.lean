import KRFRank.MixedReaction
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.Expansion
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # The product of the two Ricci eigenvalues without choosing a frame -/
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


/-- Eight times the product of the two real Ricci eigenvalues in the split frame. -/
def density (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  (metricScalarAt g x)^2 - 2 * normSq0S g x 2 (metricRicciAt g x)

def eigen (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (x : M) (e : Fin 4 → TangentSpace I x) (i : Fin 4) : ℝ :=
  if i.val < 2 then hol g J x (e 0) else hol g J x (e 2)

theorem ProductAt.diagonal (h : ProductAt g J x e) (hd : Module.finrank ℝ E = 4)
    (i j : Fin 4) :
    metricRicciAt g x (vec2 (e i) (e j)) = if i = j then eigen g J x e i else 0 := by
  rw [metricRicciAt_apply_eq_ricciTensor,h.ricci hd]
  fin_cases i <;> fin_cases j <;> norm_num [part,h.orth,eigen]

theorem ProductAt.norm (h : ProductAt g J x e) (hd : Module.finrank ℝ E = 4) :
    normSq0S g x 2 (metricRicciAt g x) =
      2 * (hol g J x (e 0)^2 + hol g J x (e 2)^2) := by
  obtain ⟨f,rfl⟩ := h.toAdapted.basis hd
  rw [normSq0S_identity_eq_sum_sq g x 2 f (metricInverseInBasis_of_orthonormal g f h.orth),
    sum_fin_two_fun]
  have eq (i j : Fin 4) : (fun k : Fin 2 => f (if k = 0 then i else j)) =
      vec2 (I := I) (f i) (f j) := by funext k; fin_cases k <;> rfl
  simp only [component0S_apply,eq,h.diagonal hd,ite_pow,zero_pow (by decide : 2 ≠ 0)]
  simp
  norm_num [Fin.sum_univ_four,eigen]
  ring

theorem ProductAt.density_eq (h : ProductAt g J x e) (hd : Module.finrank ℝ E = 4) :
    density g x = 8 * hol g J x (e 0) * hol g J x (e 2) := by
  rw [density,h.scalar hd,h.norm hd]
  ring

theorem ProductAt.density_pos (h : ProductAt g J x e) (hd : Module.finrank ℝ E = 4)
    (hp : ∀ z : TangentSpace I x, z ≠ 0 → 0 < ricciTensor g x z z) : 0 < density g x := by
  have hpos (i : Fin 4) : 0 < eigen g J x e i := by
    have he : e i ≠ 0 := by
      intro he
      have hu := h.orth i i
      simp [he] at hu
    have hh := h.diagonal hd i i
    simp [metricRicciAt_apply_eq_ricciTensor] at hh
    exact hh ▸ hp _ he
  rw [h.density_eq hd]
  exact mul_pos (mul_pos (by norm_num) (hpos 0)) (hpos 2)

end AncientKRF.TwoPlanes
end
