import KRFRank.BlockAgreement

/-! # Global smooth continuation of a block on a simply connected manifold -/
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

variable [CompactSpace M] [T2Space (TangentBundle I M)] [LocallyPathConnectedSpace M]

omit [BoundarylessManifold I M] in
theorem HorizontalPairs.block_system (h : HorizontalPairs g (nullPairs g J))
    (hk : IsKahler g J) (hc : CommutingBlocks g J) : System (BlockGerm g J) := by
  constructor
  · intro x
    obtain ⟨s,hx,ho,_,X,hX⟩ := h.block_frame hk x
    have hp : NullBlock g J (x := x) 0 := by
      refine ⟨by simp,by simp,fun u v => ?_⟩
      simp only [zero_apply,sub_zero,bisec,map_zero]
      have ha := (hk.identities x).add 0 0 0 v (J x v)
      rw [zero_add] at ha
      linarith only [ha]
    obtain ⟨f,hf,_⟩ := hX.extend ho hx hp
    exact ⟨f,hf x hx⟩
  · intro x f hf
    exact eventually_eventually_nhds.mpr hf
  · intro x f k hf hk' he
    obtain ⟨s,hx,ho,_,X,hX⟩ := h.block_frame hk x
    have hn : ∀ᶠ y in 𝓝 x, y ∈ s ∧ BlockGerm g J y f ∧ BlockGerm g J y k :=
      (show ∀ᶠ y in 𝓝 x, y ∈ s from ho.mem_nhds hx).and
        ((eventually_eventually_nhds.mpr hf).and (eventually_eventually_nhds.mpr hk'))
    obtain ⟨V,⟨ho',hx',hv⟩,hV⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp hn
    have hX' : BlockFrame g J V X :=
      ⟨fun y hy => hX.orth y (hV hy).1,
       fun y hy z hz => hX.move y (hV hy).1 z (hV hz).1⟩
    have hh := hX'.agree hc hv.isConnected.isPreconnected (f := f) (k := k)
      (fun _ hy => (hV hy).2.1) (fun _ hy => (hV hy).2.2) hx' he
    filter_upwards [ho'.mem_nhds hx'] with y hy
    exact hh hy
  intro x
  obtain ⟨s,hx,ho,hs,X,hX⟩ := h.block_frame hk x
  refine ⟨s,hx,ho,?_,fun _ _ hf hk' _ hy he =>
    hX.agree hc hs.isConnected.isPreconnected hf hk' hy he⟩
  intro y hy f hf
  exact hX.extend ho hy hf.self_of_nhds.1

structure BlockField (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (L : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y) : Prop where
  block : ∀ y, NullBlock g J (x := y) (L y)
  smooth : ∀ U V : SmoothField I M, ContMDiff I Iᵣ ∞
      (fun y => g.inner y (L y (U y)) (V y))

omit [BoundarylessManifold I M] in
theorem HorizontalPairs.block_field [SimplyConnectedSpace M] (h : HorizontalPairs g (nullPairs g J))
    (hk : IsKahler g J) (hc : CommutingBlocks g J) (hp : NullBlock g J (x := x) P) :
    ∃ L, BlockField g J L ∧ L x = P := by
  obtain ⟨s,hx,ho,_,X,hX⟩ := h.block_frame hk x
  obtain ⟨f,hf,h₀⟩ := hX.extend ho hx hp
  obtain ⟨k,hk',he⟩ := (h.block_system hk hc).global (hf x hx)
  refine ⟨fun y => k y,⟨fun y => ?_,fun U V y => ?_⟩,hk'.trans h₀⟩
  · obtain ⟨l,hl,hel⟩ := he y
    have hb := hl.self_of_nhds.1
    rw [← hel.eq_of_nhds] at hb
    exact hb
  obtain ⟨l,hl,hel⟩ := he y
  refine (hl.self_of_nhds.2 U V).congr_of_eventuallyEq ?_
  filter_upwards [hel] with z hz
  exact congrArg (fun A : FEnd => g.inner z (A (U z)) (V z)) hz


end AncientKRF.TwoPlanes
end
