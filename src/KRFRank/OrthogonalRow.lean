import KRFRank.HolTraceGeneral
import KRFRank.BisectionRow

/-! # Orthogonal contractions of curvature rows -/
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

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
theorem orth_represent (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (L : TangentSpace I x →ₗ[ℝ] ℝ) :
    ∃ z, (∀ w, L w = g.inner x z w) ∧ g.inner x z z = ∑ i, L (e i) ^ 2 := by
  let z := ∑ i, L (e i) • e i
  have h (w) : L w = g.inner x z w := by
    conv_lhs => rw [← orth_coordinates e he w]
    simp only [z,map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨z,h,?_⟩
  conv_lhs => rw [← h]
  simp only [z,map_sum,map_smul,smul_eq_mul,pow_two]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
theorem orth_pair_J (hk : IsKahler g J)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (L N : TangentSpace I x →ₗ[ℝ] ℝ) :
    ∑ i, L (J x (e i)) * N (J x (e i)) = ∑ i, L (e i) * N (e i) := by
  obtain ⟨z,hz,_⟩ := orth_represent he L
  let b := e.map (hk.linearEquiv x)
  have hb (i j) : g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    (hk.orthogonal x _ _).trans (he i j)
  change ∑ i, L (b i) * N (b i) = _
  simp only [hz,g.symm x z,← smul_eq_mul,← map_smul,← map_sum,orth_coordinates b hb,
    orth_coordinates e he]


end AncientKRF.TwoPlanes
end
