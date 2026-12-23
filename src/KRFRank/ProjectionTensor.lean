import KRFRank.MaximumProjection
import KRFRank.TurnField

/-! # Realizing the projection pairing as a smooth covariant tensor -/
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

omit [I.Boundaryless] [BoundarylessManifold I M]

def projectionTensor (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (c : ℝ) (x : M) :
    Tensor0SSpace 2 I x :=
  let L := (g.inner x).comp (maxProjection g J c x).toContinuousLinearMap
  ((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap.comp L).uncurryLeft

def projectionField (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (c : ℝ)
    (hs : ∀ U V : SmoothField I M, ContMDiff I Iᵣ ∞
      (fun y => g.inner y (maxProjection g J c y (U y)) (V y))) : B₂ := by
  let B := projectionTensor g J c
  refine ⟨B,?_⟩
  let b := Module.finBasis ℝ E
  refine (contMDiff_multilinearSection_iff_coord (TangentSpace I) ∞ b B).mpr ?_
  intro σ x₀
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hx : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let W (i : Fin 2) := tangentConstInChart (I := I) x₀ (b (σ i))
  have hW (i : Fin 2) : ∀ᶠ p in 𝓝 x₀, ContMDiffAt I I.tangent ∞ (T% (W i)) p := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with p hp
    have hc := tangentConstInChart_contMDiffOn_baseSet (n := ∞) (I := I) x₀ (b (σ i))
    exact hc.contMDiffAt (e.open_baseSet.mem_nhds hp)
  choose V hV using fun i => Flat.localize (hW i)
  refine (hs (V 0) (V 1) x₀).congr_of_eventuallyEq ?_
  filter_upwards [eventually_all.mpr hV] with p hp
  rw [continuousMultilinearMap_basis_repr]
  change (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 p (B p)).compContinuousLinearMap
    (fun _ : Fin 2 => e.symmL ℝ p) (fun a => b (σ a)) = _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    tensor0SSpaceFiberContinuousLinearEquiv_apply_apply]
  change B p (fun i => W i p) = g.inner p (maxProjection g J c p (V 0 p)) (V 1 p)
  rw [show (fun i => W i p) = fun i => V i p from (funext hp).symm]
  rfl

theorem projectionField_value (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (c : ℝ)
    (hs : ∀ U V : SmoothField I M, ContMDiff I Iᵣ ∞
      (fun y => g.inner y (maxProjection g J c y (U y)) (V y)))
    (x : M) (u v : TangentSpace I x) :
    projectionField g J c hs x (vec2 u v) = g.inner x (maxProjection g J c x u) v := rfl

end AncientKRF.TwoPlanes
end
