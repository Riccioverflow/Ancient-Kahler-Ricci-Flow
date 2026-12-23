import KRFRank.RicciTime
import KRFFlat.Energy
import DifferentialGeometry.Geometry.Connection.TensorNabla.Connection.Tangent

/-! # Rotation of all covariant slots by the complex structure

The local trivialization argument adapts the coordinate criterion used in
DifferentialGeometry/Geometry/Connection/TensorNabla/Regularity/TotalNabla0S.lean
(Apache-2.0, see LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry).
Here the slots of an arbitrary covariant field are rotated using local extensions.
-/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1000000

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
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)
variable {s : ℕ}

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
def turnField (hk : IsKahler g J) (A : TF s) : TF s := by
  let B := fun x => tensor0SPullbackCLE s (hk.linearEquiv x) (A x)
  refine ⟨B,?_⟩
  let b := Module.finBasis ℝ E
  refine (contMDiff_multilinearSection_iff_coord (TangentSpace I) ∞ b B).mpr ?_
  intro σ x₀
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hx : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let W (i : Fin s) := tangentConstInChart (I := I) x₀ (b (σ i))
  have hW (i : Fin s) : ∀ᶠ p in 𝓝 x₀, ContMDiffAt I I.tangent ∞ (T% (W i)) p := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with p hp
    have hc := tangentConstInChart_contMDiffOn_baseSet (n := ∞) (I := I) x₀ (b (σ i))
    exact hc.contMDiffAt (e.open_baseSet.mem_nhds hp)
  choose V hV using fun i => Flat.localize (hW i)
  let Z (i : Fin s) : SmoothField I M :=
    ⟨fun p => J p (V i p),hk.smooth _ (V i).contMDiff⟩
  have ha := tensor0SField_eval_smooth_slots_contMDiffAt A Z x₀
  refine ha.congr_of_eventuallyEq ?_
  filter_upwards [eventually_all.mpr hV] with p hp
  rw [continuousMultilinearMap_basis_repr]
  change (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s p (B p)).compContinuousLinearMap
    (fun _ : Fin s => e.symmL ℝ p) (fun a => b (σ a)) = A p (fun i => Z i p)
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    tensor0SSpaceFiberContinuousLinearEquiv_apply_apply]
  change B p (fun i => W i p) = A p (fun i => J p (V i p))
  simp only [B,tensor0SPullbackCLE_apply,tensor0SPullbackCLM_apply,hp]
  rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem turnField_apply (hk : IsKahler g J) (A : TF s) (x : M)
    (v : Fin s → TangentSpace I x) :
    turnField hk A x v = A x (fun i => J x (v i)) := by
  change tensor0SPullbackCLE s (hk.linearEquiv x) (A x) v = _
  rw [tensor0SPullbackCLE_apply,tensor0SPullbackCLM_apply]
  rfl

end AncientKRF.TwoPlanes
end
