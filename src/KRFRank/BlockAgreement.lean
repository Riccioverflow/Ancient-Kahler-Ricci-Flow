import KRFRank.BlockGerm
import KRFRank.BlockGap

/-! # A continuous family of block projections cannot switch branches -/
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
local notation "D" => dRm g x
variable {a b p q z w : TangentSpace I x}

open Holonomy
open DifferentialGeometry.Geometry.Metric
local notation "Vx" => TangentSpace I x
local notation "EndX" => TangentSpace I x →L[ℝ] TangentSpace I x
local notation "Jx" => LinearMap.toContinuousLinearMap (J x)
variable {U : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ}

variable {P Q : TangentSpace I x →L[ℝ] TangentSpace I x}

open Continuation
variable {y z₀ : M} {s : Set M} {X : Fin (Module.finrank ℝ E) → SmoothField I M}
local notation "FEnd" => E →L[ℝ] E


theorem zero_of_gap {Z : Type*} [TopologicalSpace Z] {V : Set Z} {r : Z → ℝ}
    (hc : IsPreconnected V) (hr : ContinuousOn r V)
    (h : ∀ z ∈ V, r z < 1 → r z = 0) {y : Z} (hy : y ∈ V) (he : r y = 0) :
    ∀ z ∈ V, r z = 0 := by
  intro z hz
  apply h z hz
  by_contra! hle
  obtain ⟨w,hw,hw'⟩ := hc.intermediate_value hy hz hr
    (show (1/2:ℝ) ∈ Icc (r y) (r z) from ⟨by rw [he]; norm_num,by linarith⟩)
  have h₀ := h w hw (by linarith only [hw'])
  linarith only [hw',h₀]

def CommutingBlocks (g : SmoothRiemannianMetric I M) (J : TangentJ I M) : Prop :=
  ∀ (x : M) (P Q : TangentSpace I x →L[ℝ] TangentSpace I x),
    NullBlock g J (x := x) P → NullBlock g J (x := x) Q → ∀ u, P (Q u) = Q (P u)

omit [BoundarylessManifold I M] [T2Space M] [I.Boundaryless] in
theorem BlockFrame.agree (h : BlockFrame g J s X) (hc : CommutingBlocks g J)
    (hs : IsPreconnected s) {f k : M → FEnd} (hf : Branch (BlockGerm g J) s f)
    (hk : Branch (BlockGerm g J) s k) (hx : x ∈ s) (he : f x = k x) : EqOn f k s := by
  let r (y : M) := ∑ i, ∑ j, |g.inner y (f y (X i y)) (X j y) - g.inner y (k y (X i y)) (X j y)|
  have hr : ContinuousOn r s := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _ z hz
    exact (((((hf z hz).self_of_nhds.2 (X i) (X j)).continuousAt).sub
      ((hk z hz).self_of_nhds.2 (X i) (X j)).continuousAt).abs).continuousWithinAt
  have hzero (y) (hyk : f y = k y) : r y = 0 := by simp [r,hyk]
  have heq (y) (hy : y ∈ s) (hy' : r y < 1) : f y = k y := by
    have hf' := (hf y hy).self_of_nhds.1
    have hk' := (hk y hy).self_of_nhds.1
    exact hf'.eq_of_close hk' (hc y _ _ hf' hk') (f := fun i => X i y) (h.orth y hy) hy'
  intro y hy
  apply heq y hy
  rw [zero_of_gap hs hr (fun z hz hl => hzero z (heq z hz hl)) hx (hzero x he) y hy]
  exact zero_lt_one


end AncientKRF.TwoPlanes
end
