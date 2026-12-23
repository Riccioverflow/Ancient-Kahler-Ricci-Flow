import KRFRank.TangentSlot
import KRFRank.FormRange

/-! # Continuous tests and their covariant derivatives on the unit tangent bundle -/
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

def unitVectors (g : SmoothRiemannianMetric I M) : Set TM :=
  {p | g.inner p.proj p.2 p.2 = 1}

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem compact_unitVectors [CompactSpace M] (g : SmoothRiemannianMetric I M) :
    IsCompact (unitVectors g) := by
  simpa only [unitVectors,mem_univ,true_and] using
    isCompact_unitTangentBundle_of_isCompact g (isCompact_univ (X := M))

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem continuous_test_form (B : B₂) :
    Continuous (fun p : TM => formAt B p.proj p.2 p.2) :=
  continuous_iff_continuousAt.mpr fun p =>
    form_cont B (FiberBundle.continuous_proj E (TangentSpace I))
      (tautological_slot p) (tautological_slot p)

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem continuous_test_derivative (g : SmoothRiemannianMetric I M)
    (B : B₂) (X : SmoothField I M) :
    Continuous (fun p : TM => metricNabla0S g B p.proj (vec3 (X p.proj) p.2 p.2)) := by
  let b := fun p : TM => p.proj
  let A := metricNabla0S g B
  let V : Fin 3 → (p : TM) → TangentSpace I (b p) := ![fun p => X (b p),fun p => p.2,fun p => p.2]
  have hb : Continuous b := FiberBundle.continuous_proj E (TangentSpace I)
  have hv (i : Fin 3) : Continuous (fun p : TM =>
      TotalSpace.mk' E (E := fun x : M => TangentSpace I x) (b p) (V i p)) := by
    fin_cases i
    · exact X.contMDiff.continuous.comp hb
    · exact continuous_id
    · exact continuous_id
  have hA : Continuous (fun p : TM =>
      TotalSpace.mk' (Tensor0SModel 3 ℝ E) (E := fun y : M => Tensor0SSpace 3 I y)
        (b p) (A (b p))) := A.contMDiff.continuous.comp hb
  have hc := continuous_section_apply_base (𝕜 := ℝ) (I := I) (M := M) (P := TM)
    (n := 3) b hb (fun p => A (b p)) hA V hv
  refine hc.congr fun p => ?_
  have he : (fun i => V i p) = vec3 (I := I) (X p.proj) p.2 p.2 := by
    funext i; fin_cases i <;> rfl
  rw [he]
  rfl


end AncientKRF.TwoPlanes
end
