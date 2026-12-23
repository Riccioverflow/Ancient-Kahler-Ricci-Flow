import KRFRank.RicciTime
import KRFRank.PlaneDensity
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr

/-! # Contraction with Ricci in a diagonal frame and its complex rotation -/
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


omit [T2Space M] [BoundarylessManifold I M] [CompleteSpace E] [I.Boundaryless] in
theorem orth_tensor02
    (hf : ∀ i j, g.inner x (f i) (f j) = if i = j then 1 else 0)
    (A B : Tensor0SSpace 2 I x) :
    inner0S g x 2 A B = ∑ i, ∑ j, A (vec2 (f i) (f j)) * B (vec2 (f i) (f j)) := by
  rw [inner0S_identity_eq_sum g x 2 f (metricInverseInBasis_of_orthonormal g f hf),
    sum_fin_two_fun]
  have he (i j : ι) : (fun k : Fin 2 => f (if k = 0 then i else j)) =
      vec2 (I := I) (f i) (f j) := by funext k; fin_cases k <;> rfl
  simp only [component0S_apply,he]

omit [I.Boundaryless] in
theorem ricci_components
    (hf : ∀ i j, g.inner x (f i) (f j) = if i = j then 1 else 0) :
    normSq0S g x 2 (metricRicciAt g x) = ∑ i, ∑ j, ricciTensor g x (f i) (f j) ^ 2 := by
  rw [normSq0S,orth_tensor02 (f := f) hf]
  simp only [metricRicciAt_apply_eq_ricciTensor,sq]

omit [I.Boundaryless] in
theorem ricci_inner
    (hf : ∀ i j, g.inner x (f i) (f j) = if i = j then 1 else 0)
    (hr : ∀ i j, ricciTensor g x (f i) (f j) = if i = j then r i else 0)
    (A : Tensor0SSpace 2 I x) :
    inner0S g x 2 (metricRicciAt g x) A = ∑ i, r i * A (vec2 (f i) (f i)) := by
  rw [orth_tensor02 (f := f) hf]
  simp [metricRicciAt_apply_eq_ricciTensor,hr,ite_mul]

omit [I.Boundaryless] in
theorem ricci_diagonal_norm
    (hf : ∀ i j, g.inner x (f i) (f j) = if i = j then 1 else 0)
    (hr : ∀ i j, ricciTensor g x (f i) (f j) = if i = j then r i else 0) :
    normSq0S g x 2 (metricRicciAt g x) = ∑ i, r i ^ 2 := by
  rw [ricci_components (f := f) hf]
  simp [hr,ite_pow]

theorem ricci_inner_rotate (hk : IsKahler g J)
    (hf : ∀ i j, g.inner x (f i) (f j) = if i = j then 1 else 0)
    (hr : ∀ i j, ricciTensor g x (f i) (f j) = if i = j then r i else 0)
    (A : Tensor0SSpace 2 I x) :
    inner0S g x 2 (metricRicciAt g x) A = ∑ i, r i * A (vec2 (J x (f i)) (J x (f i))) := by
  exact ricci_inner (g := g) (f := f.map (hk.linearEquiv x)) (r := r)
    (fun i j => (hk.orthogonal x _ _).trans (hf i j))
    (fun i j => (hk.ricci_J x _ _).trans (hr i j)) A

omit [I.Boundaryless] [CompleteSpace E] in
theorem ricci_diagonal_square
    (hf : ∀ i j, g.inner x (f i) (f j) = if i = j then 1 else 0)
    (hr : ∀ i j, ricciTensor g x (f i) (f j) = if i = j then r i else 0) (i : ι) :
    ricciTensor g x (ricciSharp g x (f i)) (f i) = r i ^ 2 := by
  conv_lhs => arg 1; rw [← orth_coordinates f hf (ricciSharp g x (f i))]
  simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,inner_ricciSharp_right]
  simp [hr,sq]

end AncientKRF.TwoPlanes
end
