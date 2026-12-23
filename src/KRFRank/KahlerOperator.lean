import KRFRank.SlotCommutator
import KRFRank.PlaneInvolution
import DifferentialGeometry.Geometry.Curvature.Coordinates.ChartRiemannTensor

/-! # The action of the curvature operator in the Kähler convention -/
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


local notation "K" => riemannOp (metricCov g) x
local notation "T" => paperRm g x
local notation "j" => J x
variable {a b p q z w : TangentSpace I x}


theorem inner_operator (g : SmoothRiemannianMetric I M) (x : M) (a b z w : TangentSpace I x) :
    g.inner x w (riemannOp (metricCov g) x a b z) = -paperRm g x a b z w := by
  rw [paperRm,neg_neg,eq_inner_riem]
  rfl

theorem operator_skew (hk : IsKahler g J) (a b z w : TangentSpace I x) :
    g.inner x (K a b z) w = -g.inner x z (K a b w) := by
  have k := hk.identities x
  rw [g.symm,inner_operator,inner_operator,k.pair a b z w,k.skew z w,k.pair w z]

theorem operator_J (hk : IsKahler g J) (a b z : TangentSpace I x) :
    K a b (j z) = j (K a b z) := by
  apply inner_ext g
  intro w
  have hh := hk.orthogonal x (j w) (K a b z)
  rw [hk.square,map_neg,neg_apply] at hh
  have hk' := (hk.identities x).moveJ_last a b z w
  rw [inner_operator,hk']
  rw [inner_operator] at hh
  linarith only [hh]

theorem operator_orthogonal (hk : IsKahler g J) (a b z : TangentSpace I x) :
    g.inner x z (K a b z) = 0 := by
  have h := operator_skew hk a b z z
  rw [g.symm] at h
  linarith

end AncientKRF.TwoPlanes
end
