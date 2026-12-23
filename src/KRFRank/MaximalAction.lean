import KRFRank.ThreeSlots
import KRFRank.CurvatureSlots
import KRFRank.KahlerOperator

/-! # The curvature commutator of the first variation at a maximizing line -/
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
local notation "D" => dRm g x
variable {a b p q z w : TangentSpace I x}

variable [CompactSpace M] [ConnectedSpace M]
variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

namespace MaxFamily
variable (h : MaxFamily g J c) (hu : MaxLine g J u c)
include h hu

theorem first_action (a b w : TangentSpace I x) :
    let y := K a b u
    2 * T u (j y) u w + T u (j u) y w = c * g.inner x (j y) w := by
  have ht : threeSlots g J c x (vec4 u (j u) u w) := ⟨u,w,hu,rfl⟩
  have hh := h.three.curvature4 ht a b
  have he (v y z t : TangentSpace I x) : metricRm04 g x (vec4 v y z t) = -T v y z t := by
    change metricRm04 g x (vec4 v y z t) = - -metricRm04 g x (vec4 v y z t)
    rw [neg_neg]
  simp only [he] at hh
  rw [(h.kahler.identities x).exchange,operator_J h.kahler,hu.third] at hh
  have hk := operator_skew h.kahler a b (j u) w
  rw [operator_J h.kahler] at hk
  dsimp only
  linarith only [hh,congrArg (c * ·) hk]

theorem derivative_action (a b p w : TangentSpace I x) :
    let y := K a b u
    D p y (j u) u w + D p u (j y) u w + D p u (j u) y w = 0 := by
  have ht : freeSlot (threeSlots g J c) x (Fin.cons p (vec4 u (j u) u w)) := by
    rw [freeSlot,Fin.tail_cons]
    exact ⟨u,w,hu,rfl⟩
  have hh := h.three.prepend.curvature5 ht a b
  change D (K a b p) u (j u) u w + D p (K a b u) (j u) u w + D p u (K a b (j u)) u w +
    D p u (j u) (K a b u) w + D p u (j u) u (K a b w) = 0 at hh
  rw [h.three_derivative hu,h.three_derivative hu,operator_J h.kahler,zero_add,add_zero] at hh
  exact hh

end MaxFamily

end AncientKRF.TwoPlanes
end
