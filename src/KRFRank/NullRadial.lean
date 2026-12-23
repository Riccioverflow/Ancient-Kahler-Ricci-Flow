import KRFRank.NullIsometry
import KRFRank.ProjectionRadial

/-! # Local parallel frames preserving the space of zero bisections -/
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


variable {y : M} {b t : ℝ} {γ : ℝ → M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction

open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
variable [T2Space (TangentBundle I M)]


omit [BoundarylessManifold I M] in
theorem HorizontalPairs.radial [CompactSpace M] (h : HorizontalPairs g (nullPairs g J))
    (hk : IsKahler g J) (x : M) :
    ∀ᶠ y in 𝓝 x, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y,
      NullIsometry g J (x := x) (y := y) A ∧
      ∀ w, A w = radialTransportSection g x w y := by
  filter_upwards [nearby_radial_paths g x] with y hy
  obtain ⟨γ,hγ,h₀,h₁,hs⟩ := hy
  let W (v : E) (s : ℝ) := radialTransportSection g x v (γ s)
  have hh : ∃ A : TangentSpace I (γ 0) ≃ₗ[ℝ] TangentSpace I (γ 1),
      NullIsometry g J (x := γ 0) (y := γ 1) A ∧ ∀ v : E, A (W v 0) = W v 1 := by
    refine ⟨_,h.isometry hk hγ zero_lt_one,fun v => ?_⟩
    exact (stationary_endpoint (g := g) hγ zero_lt_one (W v) (fun t _ => hs v t)).symm
  have hz (a : E) : radialTransportSection g x a x = a :=
    radialTransportSection_center g x a 0
      (by change ‖(0:E)‖ < _; rw [norm_zero]; exact Geodesic.radialRadius_pos g x)
  let P (p q : M) := ∃ A : TangentSpace I p ≃ₗ[ℝ] TangentSpace I q,
    NullIsometry g J (x := p) (y := q) A ∧
    ∀ v : E, A (radialTransportSection g x v p) = radialTransportSection g x v q
  obtain ⟨A,hA,he⟩ := (congrArg₂ P h₀ h₁).mp hh
  exact ⟨A,hA,fun v => (congrArg A (hz v)).symm.trans (he v)⟩

omit [BoundarylessManifold I M] in
theorem HorizontalPairs.extend_frame [CompactSpace M] (h : HorizontalPairs g (nullPairs g J))
    (hk : IsKahler g J) (x : M) (e : Fin Rk → TangentSpace I x)
    (L : TangentSpace I x →L[ℝ] TangentSpace I x) :
    ∃ X Y : Fin Rk → SmoothField I M,
      (∀ i, X i x = e i) ∧ (∀ i, Y i x = L (e i)) ∧
      ∀ᶠ y in 𝓝 x, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y,
        NullIsometry g J (x := x) (y := y) A ∧
        (∀ i, X i y = A (e i)) ∧ ∀ i, Y i y = A (L (e i)) := by
  obtain ⟨_,X,_,_,hX⟩ := exists_localized_radial_transport_sections g x e
  obtain ⟨_,Y,_,_,hY⟩ := exists_localized_radial_transport_sections g x (fun i => L (e i))
  have hz (a) : radialTransportSection g x a x = a :=
    radialTransportSection_center g x a 0
      (by change ‖(0:E)‖ < _; rw [norm_zero]; exact Geodesic.radialRadius_pos g x)
  refine ⟨X,Y,fun i => (hX.self_of_nhds i).trans (hz _),
    fun i => (hY.self_of_nhds i).trans (hz _),?_⟩
  filter_upwards [hX,hY,h.radial hk x] with y hx hy ha
  obtain ⟨A,hA,he⟩ := ha
  exact ⟨A,hA,fun i => (hx i).trans (he _).symm,fun i => (hy i).trans (he _).symm⟩


end AncientKRF.TwoPlanes
end
