import KRFRank.NullBlock
import KRFRank.Monodromy

/-! # Frames identified by isometries preserving the zero bisections -/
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

variable {A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y}

section
omit [BoundarylessManifold I M] [T2Space M] [I.Boundaryless]

theorem NullIsometry.join (hA : NullIsometry g J A)
    {B : TangentSpace I y ≃ₗ[ℝ] TangentSpace I z₀}
    (hB : NullIsometry g J B) : NullIsometry g J (x := x) (y := z₀) (A.trans B) := by
  refine ⟨fun u v => (hB.inner _ _).trans (hA.inner u v),fun u => ?_,fun u v =>
    (hB.null _ _).trans (hA.null u v)⟩
  change B (A (J x u)) = J z₀ (B (A u))
  rw [hA.complex,hB.complex]

omit [CompleteSpace E] [IsManifold I ∞ M] in
theorem carry_action (A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y) (P : EndX) (w : Vx) :
    carry A P (A w) = A (P w) := by
  change A (P (A.symm (A w))) = _
  rw [A.symm_apply_apply]

theorem NullIsometry.block (h : NullIsometry g J A) (hp : NullBlock g J (x := x) P) :
    NullBlock g J (x := y) (carry A P) := by
  constructor
  · intro u v
    obtain ⟨u,rfl⟩ := A.surjective u
    obtain ⟨v,rfl⟩ := A.surjective v
    rw [carry_action,carry_action,h.inner,h.inner,hp.symm]
  · intro u
    obtain ⟨u,rfl⟩ := A.surjective u
    rw [carry_action,carry_action,hp.idem]
  intro u v
  obtain ⟨u,rfl⟩ := A.surjective u
  obtain ⟨v,rfl⟩ := A.surjective v
  rw [carry_action,carry_action,← map_sub]
  exact (h.null _ _).mpr (hp.mixed u v)

structure BlockFrame (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (s : Set M)
    (X : Fin Rk → SmoothField I M) : Prop where
  orth : ∀ y ∈ s, ∀ i j, g.inner y (X i y) (X j y) = if i = j then 1 else 0
  move : ∀ y ∈ s, ∀ z ∈ s, ∃ A : TangentSpace I y ≃ₗ[ℝ] TangentSpace I z,
    NullIsometry g J (x := y) (y := z) A ∧ ∀ i, A (X i y) = X i z

end

omit [BoundarylessManifold I M] in
theorem HorizontalPairs.block_frame [CompactSpace M] [T2Space (TangentBundle I M)]
    [LocallyPathConnectedSpace M] (h : HorizontalPairs g (nullPairs g J)) (hk : IsKahler g J)
    (x : M) : ∃ s : Set M, x ∈ s ∧ IsOpen s ∧ IsPathConnected s ∧ ∃ X, BlockFrame g J s X := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis g x
  obtain ⟨X,_,_,_,hh⟩ := h.extend_frame hk x e 0
  obtain ⟨s,⟨ho,hx,hc⟩,hs⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp hh
  refine ⟨s,hx,ho,hc,X,?_,?_⟩
  · intro y hy i j
    obtain ⟨A,hA,h₁,_⟩ := hs hy
    rw [h₁,h₁,hA.inner,he]
  intro y hy z hz
  obtain ⟨A,hA,h₁,_⟩ := hs hy
  obtain ⟨B,hB,h₂,_⟩ := hs hz
  refine ⟨_,hA.reverse.join hB,fun i => ?_⟩
  change B (A.symm (X i y)) = _
  rw [h₁,h₂,A.symm_apply_apply]


end AncientKRF.TwoPlanes
end
