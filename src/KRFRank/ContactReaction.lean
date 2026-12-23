import KRFRank.ContactAxis
import KRFRank.EinsteinLine

/-! # Horizontal Laplacian bound with vertical contact errors -/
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

variable {η : ℝ}
namespace LineContact
variable (h : LineContact g J u c η)
include h
local notation "U" => bisectionRow (IsKahler.identities (LineContact.kahler h) x) (paperRm_smul g x) u

theorem reaction :
    curvatureQuadraticCombination g (metricRm04 g) x (vec4 u (J x u) u (J x u)) ≤
      (c+η/2)*ricciTensor g x u u + (Rk:ℝ)*((Rk:ℝ)+2)*η^2 := by
  obtain ⟨f,i,j,_,hf,hi,hj⟩ := through_line h.kahler h.unit
  rw [hol_reaction_sum h.kahler hf]
  calc
    _ ≤ ∑ a, ((c/2+η/4)*U (f a) (f a) + ((Rk:ℝ)+2)*η^2) := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases ha : i = a
      · rw [← ha,hi]
        exact h.first_axis hf hi
      by_cases hb : j = a
      · rw [← hb,hj]
        exact h.second_axis hf hj
      have h₁ : g.inner x u (f a) = 0 := by rw [← hi,hf]; simp [ha]
      have h₂ : g.inner x (J x u) (f a) = 0 := by rw [← hj,hf]; simp [hb]
      apply (h.transverse_row hf (by simp [hf]) h₁ h₂).trans
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by simp) (sq_nonneg η))
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,← Finset.mul_sum,bisectionRow_diag,bisectional_trace h.kahler hf]
      ring

theorem laplacian (he : Einstein g l) (hl : 0 < l) :
    roughLap0SField g (metricRm04 g) x (vec4 u (J x u) u (J x u)) ≤
      η*l + 2*(Rk:ℝ)*((Rk:ℝ)+2)*η^2 := by
  rw [he.line_laplacian hl h.kahler,h.value]
  have ht := h.reaction
  rw [he x,h.unit,mul_one] at ht
  linarith only [ht]

end LineContact

end AncientKRF.TwoPlanes
end
