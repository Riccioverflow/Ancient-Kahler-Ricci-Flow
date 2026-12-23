import KRFRank.MaxTransverse

/-! # The norm of a transverse row and its equality case -/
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

namespace MaxLine
variable (h : MaxLine g J u c)
include h
local notation "U" => bisectionRow (IsKahler.identities (MaxLine.kahler h) x) (paperRm_smul g x) u

theorem row_residual (z : TangentSpace I x) (a : ℝ) :
    U (a • v - z) (a • v - z) = a^2 * U v v - 2*a*U v z + U z z := by
  rw [map_sub,map_smul,smul_eq_mul,bisectionRow_symm _ _ u _ v,
    bisectionRow_symm _ _ u (a • v - z) z,map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    bisectionRow_symm _ _ u z v]
  ring

theorem row_rep (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (ho : g.inner x u v = 0) (hj : g.inner x (J x u) v = 0) :
    ∃ z, (∀ w, U v w = g.inner x z w) ∧ g.inner x z z = ∑ i, U v (e i)^2 ∧
      g.inner x u z = 0 ∧ g.inner x (J x u) z = 0 := by
  obtain ⟨z,hz,hz'⟩ := orth_represent he (U v)
  refine ⟨z,hz,hz',?_,?_⟩
  · rw [g.symm,← hz,bisectionRow_symm,h.mixed,ho,mul_zero]
  rw [g.symm,← hz,bisectionRow_symm,h.mixed_J,hj,mul_zero]

theorem row_square (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hc : 0 < c) (ho : g.inner x u v = 0) (hj : g.inner x (J x u) v = 0) :
    (∑ i, U v (e i)^2) ≤ c/2 * U v v ∧
    ((∑ i, U v (e i)^2) = c/2 * U v v →
      ∃ w, U w w = 0 ∧ g.inner x u w = 0 ∧ g.inner x (J x u) w = 0 ∧
      ∀ t, U v t = c/2 * g.inner x v t - g.inner x w t) := by
  obtain ⟨z,hz,hz',ho',hj'⟩ := h.row_rep he ho hj
  let w := (c/2) • v - z
  have hn : 0 ≤ U w w := h.bk u w
  have hu : U w w ≤ c/2 * (c/2 * U v v - ∑ i, U v (e i)^2) := by
    unfold w
    rw [h.row_residual,hz z,← hz']
    linarith only [h.transverse ho' hj']
  constructor
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hn.trans hu) (half_pos hc))
  intro heq
  rw [heq,sub_self,mul_zero] at hu
  refine ⟨w,hu.antisymm hn,by simp [w,ho,ho'],by simp [w,hj,hj'],fun t => ?_⟩
  rw [hz]
  simp only [w,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,sub_sub_cancel]

end MaxLine

end AncientKRF.TwoPlanes
end
