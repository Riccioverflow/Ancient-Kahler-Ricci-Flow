import KRFRank.TransverseOperator
import KRFRank.DerivativeKahler

/-! # The first derivative of the bisectional row vanishes in curvature directions -/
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

theorem derivative_transverse (hv : g.inner x v v = 1) (ho : g.inner x u v = 0)
    (hi : g.inner x (j u) v = 0) (p w : TangentSpace I x) :
    D p u (j u) (K u v u) (j w) = 0 := by
  have k := derivative_identities h.kahler p
  let y := K u v u
  have h₁ := h.derivative_action hu u v p (j w)
  have h₂ := h.derivative_action hu u (j v) p w
  dsimp only at h₁ h₂
  rw [k.exchange] at h₁
  rw [h.transverse_operator hu hv ho hi,k.exchange,h.kahler.square,
    k.neg₂,k.moveJ_last] at h₂
  have hs : D p u (j u) y (j w) = D p u y u w + D p u (j y) u (j w) :=
    k.bisectionRow_split (dRm_smul g x p) u y w
  unfold y at hs
  linarith only [h₁,h₂,hs]

theorem null_curvature (hv : bisec T (j) u v = 0) (a b : TangentSpace I x) :
    T a b u v = 0 := by
  have k := h.kahler.identities x
  have hh := h.first_action hu a b (j v)
  dsimp only at hh
  rw [h.kahler.orthogonal,g.symm,inner_operator,
    k.pair u (j (K a b u)) u (j v),
    h.null_section hu ((k.b_J_right u v).trans hv),
    k.pair u (j u) (K a b u) (j v),k.exchange,
    k.pair v (j (K a b u)),null_row hu hv] at hh
  apply neg_eq_zero.mp
  apply (mul_eq_zero.mp (show c * -T a b u v = 0 by linarith only [hh])).resolve_left
  exact h.positive.ne'

end MaxFamily

end AncientKRF.TwoPlanes
end
