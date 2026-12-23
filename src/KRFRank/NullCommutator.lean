import KRFRank.NullParallel
import KRFRank.SlotCommutator
import KRFRank.OrderParallel

/-! # Curvature acts infinitesimally on all tests vanishing on null pairs -/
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


def nullSlots (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (x : M) (z : Fin 2 → TangentSpace I x) : Prop :=
  bisec (paperRm g x) (J x) (z 0) (z 1) = 0

variable [CompactSpace M]

omit [BoundarylessManifold I M] in
theorem HorizontalPairs.transported (h : HorizontalPairs g (nullPairs g J)) (hk : IsKahler g J)
    (hb : ∀ y : M, ∀ z w, bisec (paperRm g y) (J y) z w = 0 → B y (vec2 z w) = 0) :
    TransportedSlots g (nullSlots g J) B := by
  intro γ hγ z hn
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
  have h₀ : bisec (paperRm g (γ 0)) (J (γ 0)) (U 0) (V 0) = 0 := by
    rw [hu,hv]
    exact hn
  have hh := (h.transport hk hγ zero_lt_one hU hV t ht).mpr h₀
  refine ⟨hh,?_⟩
  rw [he,← hz,hb _ _ _ hh,hb _ _ _ h₀]

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem HorizontalPairs.commutator (h : HorizontalPairs g (nullPairs g J)) (hk : IsKahler g J)
    (hb : ∀ y : M, ∀ z w, bisec (paperRm g y) (J y) z w = 0 → B y (vec2 z w) = 0)
    (hn : bisec (paperRm g x) (J x) u v = 0) (a b : TangentSpace I x) :
    let R := riemannOp (metricCov g) x a b
    B x (vec2 (R u) v) + B x (vec2 u (R v)) = 0 := by
  let R := riemannOp (metricCov g) x a b
  let z := vec2 (I := I) u v
  have he := (h.transported hk hb).commutator (x := x) (z := z) hn a b
  have hu : Function.update z 0 (R (z 0)) = vec2 (I := I) (R u) v := by
    funext i; fin_cases i <;> rfl
  have hv : Function.update z 1 (R (z 1)) = vec2 (I := I) u (R v) := by
    funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_two,hu,hv] at he
  exact he


end AncientKRF.TwoPlanes
end
