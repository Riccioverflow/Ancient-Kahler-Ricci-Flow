import KRFRank.BlockTransport

/-! # The symmetric form of a continued projection is parallel -/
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


variable {L : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    {U V : ∀ t, TangentSpace I (γ t)}

variable [CompactSpace M]
namespace BlockField

variable (hl : BlockField g J L) (h : HorizontalPairs g (nullPairs g J))
    (hk : IsKahler g J) (hc : CommutingBlocks g J)
include hl h hk hc

omit [BoundarylessManifold I M] in
theorem projection_slots : TransportedSlots g (fun _ _ => True) hl.tensor := by
  intro γ hγ z _
  obtain ⟨U,hu,hU,_⟩ := transport_line_on hk hγ zero_lt_one (z 0)
  obtain ⟨V,hv,hV,_⟩ := transport_line_on hk hγ zero_lt_one (z 1)
  let W := ![U,V]
  have he (t : ℝ) : (fun i => W i t) = vec2 (I := I) (U t) (V t) := by
    funext i; fin_cases i <;> rfl
  have hz : vec2 (I := I) (U 0) (V 0) = z := by
    rw [hu,hv]
    funext i; fin_cases i <;> rfl
  refine ⟨W,(he 0).trans hz,?_,?_⟩
  · intro i; fin_cases i <;> first | exact hU | exact hV
  intro t ht
  refine ⟨trivial,?_⟩
  rw [he,← hz,hl.value,hl.value]
  rcases ht.1.eq_or_lt with rfl | hp
  · rfl
  have hsub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  exact hl.along h hk hc hγ hp (U := U) (V := V) (fun _ hr => hU _ (hsub hr))
    (fun _ hr => hV _ (hsub hr))

omit [BoundarylessManifold I M] in
theorem projection_parallel [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] (x : M) :
    metricNabla0S g hl.tensor x = 0 := by
  ext z
  change metricNabla0S g hl.tensor x z = 0
  have he := (hl.projection_slots h hk hc).derivative (x := x) (z := Fin.tail z) trivial (z 0)
  rwa [Fin.cons_self_tail] at he

end BlockField


end AncientKRF.TwoPlanes
end
