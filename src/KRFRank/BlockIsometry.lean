import KRFRank.BlockCarry

/-! # Identification of the null bisections at arbitrary points -/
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


omit [BoundarylessManifold I M] in
theorem HorizontalPairs.between [CompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
    (h : HorizontalPairs g (nullPairs g J)) (hk : IsKahler g J) (x y : M) :
    ∃ A, NullIsometry g J (x := x) (y := y) A := by
  let V := {z : M | ∃ A, NullIsometry g J (x := x) (y := z) A}
  have hx : x ∈ V := ⟨LinearEquiv.refl _ _,fun _ _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩
  have ho : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨A,hA⟩
    filter_upwards [h.radial hk z] with w hw
    obtain ⟨B,hB,_⟩ := hw
    exact ⟨_,hA.join hB⟩
  have hc : IsOpen Vᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    filter_upwards [h.radial hk z] with w hw
    obtain ⟨B,hB,_⟩ := hw
    rintro ⟨A,hA⟩
    exact hz ⟨_,hA.join hB.reverse⟩
  have he : V = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc,ho⟩ ⟨x,hx⟩
  exact (show y ∈ V by rw [he]; trivial)

def StrictBK (g : SmoothRiemannianMetric I M) (J : TangentJ I M) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), u ≠ 0 → v ≠ 0 →
    0 < bisec (paperRm g x) (J x) u v

omit [BoundarylessManifold I M] in
theorem HorizontalPairs.null_everywhere [CompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle I M)] (h : HorizontalPairs g (nullPairs g J)) (hk : IsKahler g J)
    (hb : ∀ x, BKAt g J x) (hn : ¬ StrictBK g J) (x : M) :
    ∃ u v : TangentSpace I x, u ≠ 0 ∧ v ≠ 0 ∧ bisec (paperRm g x) (J x) u v = 0 := by
  unfold StrictBK at hn
  push Not at hn
  obtain ⟨y,u,v,hu,hv,he⟩ := hn
  obtain ⟨A,hA⟩ := h.between hk y x
  exact ⟨A u,A v,(map_ne_zero_iff A A.injective).mpr hu,(map_ne_zero_iff A A.injective).mpr hv,
    (hA.null u v).mpr (he.antisymm ((complexBK_iff (hk.identities y)).mp (hb y) _ _))⟩


end AncientKRF.TwoPlanes
end
