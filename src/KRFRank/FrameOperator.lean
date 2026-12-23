import KRFRank.ActionTensor
import KRFRank.ProjectionRegularity

/-! # Smooth operators given by two lists of vector fields -/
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


variable {X Y : Fin (Module.finrank ℝ E) → SmoothField I M}

def frameOperator (g : SmoothRiemannianMetric I M)
    (X Y : Fin Rk → SmoothField I M) (y : M) : TangentSpace I y →L[ℝ] TangentSpace I y :=
  ∑ i, (g.inner y (X i y)).smulRight (Y i y)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E]
    [FiniteDimensional ℝ E] in
theorem frameOperator_eval (g : SmoothRiemannianMetric I M)
    (X Y : Fin Rk → SmoothField I M) (y : M) (w : TangentSpace I y) :
    frameOperator g X Y y w = ∑ i, g.inner y (X i y) w • Y i y := by
  simp only [frameOperator,sum_apply,ContinuousLinearMap.smulRight_apply]

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M]
    [FiniteDimensional ℝ E] in
theorem frameOperator_smooth (g : SmoothRiemannianMetric I M)
    (X Y : Fin Rk → SmoothField I M) (U V : SmoothField I M) :
    ContMDiff I Iᵣ ∞ (fun y => g.inner y (frameOperator g X Y y (U y)) (V y)) := by
  simp only [frameOperator_eval,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  apply contMDiff_finsetSum
  intro i _
  exact (Metric.contMDiff_metric_inner g (X i) U).mul
    (Metric.contMDiff_metric_inner g (Y i) V)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E]
    [FiniteDimensional ℝ E] in
theorem frameOperator_action
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y)
    (L : TangentSpace I x →L[ℝ] TangentSpace I x)
    (ha : ∀ u v, g.inner y (A u) (A v) = g.inner x u v)
    (hx : ∀ i, X i y = A (e i)) (hy : ∀ i, Y i y = A (L (e i))) (w : TangentSpace I x) :
    frameOperator g X Y y (A w) = A (L w) := by
  rw [frameOperator_eval]
  simp only [hx,hy,ha]
  conv_rhs => rw [← orth_coordinates e he w]
  simp only [map_sum,map_smul]


end AncientKRF.TwoPlanes
end
