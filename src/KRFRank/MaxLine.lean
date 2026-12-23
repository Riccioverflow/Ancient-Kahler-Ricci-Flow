import KRFRank.LineFrame
import KRFRank.OrthogonalRow

/-! # The bisectional form at a maximizing complex line -/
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

structure MaxLine (g : SmoothRiemannianMetric I M) (J : TangentJ I M) {x : M}
    (u : TangentSpace I x) (c : ℝ) : Prop where
  kahler : IsKahler g J
  bk : NonnegBK (paperRm g x) (J x)
  unit : g.inner x u u = 1
  value : bisec (paperRm g x) (J x) u u = c
  bound : ∀ w, g.inner x w w = 1 → bisec (paperRm g x) (J x) w w ≤ c

namespace MaxLine
variable (h : MaxLine g J u c)
include h
local notation "U" => bisectionRow (IsKahler.identities (MaxLine.kahler h) x) (paperRm_smul g x) u

theorem mixed_zero (hv : g.inner x u v = 0) : U u v = 0 := by
  by_cases h₀ : v = 0
  · rw [h₀,map_zero]
  obtain ⟨a,ha,hv'⟩ := unit_scale h₀ g
  have h₁ : g.inner x u (a • v) = 0 := by rw [map_smul,smul_eq_mul,hv,mul_zero]
  have he : U u (a • v) = 0 := by
    apply (h.kahler.identities x).hol_mixed (paperRm_smul g x)
    intro r
    rw [h.value,← pencil_norm h.unit hv' h₁]
    exact hol_homogeneous h.kahler h.bound _
  rw [map_smul,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left ha.ne'

theorem mixed (z : TangentSpace I x) : U u z = c * g.inner x u z := by
  have ho : g.inner x u (z - g.inner x u z • u) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,h.unit,mul_one,sub_self]
  have hv : U u u = c := h.value
  have he := h.mixed_zero ho
  rw [map_sub,map_smul,smul_eq_mul,hv] at he
  exact (sub_eq_zero.mp he).trans (mul_comm _ _)

theorem mixed_J (z : TangentSpace I x) : U (J x u) z = c * g.inner x (J x u) z := by
  rw [bisectionRow_J,h.mixed]
  have hk := h.kahler.orthogonal x u (J x z)
  rw [h.kahler.square,map_neg] at hk
  rw [← hk,mul_neg,neg_neg]

omit [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] in
theorem transverse_J (ho : g.inner x (J x u) v = 0) : g.inner x u (J x v) = 0 := by
  have hk := h.kahler.orthogonal x u (J x v)
  rw [h.kahler.square,map_neg,ho,neg_zero] at hk
  exact hk.symm

end MaxLine

end AncientKRF.TwoPlanes
end
