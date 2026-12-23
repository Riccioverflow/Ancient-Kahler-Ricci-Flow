import KRFRank.LineReaction
import KRFRank.MaxLine

/-! # Contributions of the two real directions in the maximizing complex line -/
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

variable (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
include he

theorem axial_reaction (hv : g.inner x v v = 1) (hev : ∀ z, U v z = c * g.inner x v z)
    (hk : ∀ z, (paperRm g x u v u z - paperRm g x u (J x v) u (J x z))^2 = (U v z)^2) :
    lineReaction (paperRm g x) (J x) e u v = c/2 * U v v := by
  have h₀ (z) : paperRm g x u (J x u) v (J x z) = U v z := rfl
  calc
    _ = c^2/2 * ∑ i, g.inner x (e i) v ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hk,h₀,hev,g.symm x v]
      ring
    _ = _ := by rw [parseval_frame he,hev,hv]; ring

theorem self_reaction :
    lineReaction (paperRm g x) (J x) e u u = c/2 * U u u := by
  refine h.axial_reaction he h.unit h.mixed ?_
  intro z
  have hz : paperRm g x u u u z = 0 := by linarith only [(h.kahler.identities x).skew u u u z]
  rw [hz,zero_sub,neg_sq]
  rfl

theorem rotate_reaction :
    lineReaction (paperRm g x) (J x) e u (J x u) = c/2 * U (J x u) (J x u) := by
  refine h.axial_reaction he ((h.kahler.orthogonal x _ _).trans h.unit) h.mixed_J ?_
  intro z
  have k := h.kahler.identities x
  have hz : paperRm g x u u u (J x z) = 0 := by linarith only [k.skew u u u (J x z)]
  rw [bisectionRow_split,h.kahler.square,k.neg₂,hz,neg_zero,sub_zero,add_zero]

end MaxLine

end AncientKRF.TwoPlanes
end
