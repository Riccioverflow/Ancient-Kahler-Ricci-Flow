import KRFRank.DensityIntegral
import KRFRank.Quadratic

/-! # Exact volume polynomial along a compact ancient Kähler surface flow -/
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

set_option maxHeartbeats 1000000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open Set Filter
open scoped Topology
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Geometry.Metric.Coordinates
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open MeasureTheory

variable [SigmaCompactSpace M] {F : AncientFlow I M} {t : ℝ}

variable [CompactSpace M]

theorem volume_polynomial (hk : F.Kahler J) (hb : F.HasBK J)
    (hd : Module.finrank ℝ E = 4) (ht : t ≤ 0) :
    integratedScalar F t = integratedScalar F 0 - t * integratedDensity F 0 ∧
    totalVolume F t = totalVolume F 0 - t * integratedScalar F 0 + t^2 * integratedDensity F 0 / 2 := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  have hv : ContinuousOn (totalVolume F) (Iic 0) :=
    integral_continuous F (f := fun _ _ => 1) continuousOn_const
  have hs : ContinuousOn (integratedScalar F) (Iic 0) :=
    integral_continuous F (f := F.S.scalar) F.onPast.scalarCont
  apply quadratic_past hv hs (fun s h => volume_time F h) _ ht
  intro s h
  rw [← integrated_density_constant hk hb hd h.le]
  exact total_scalar_time F h

theorem discriminant_conserved (hk : F.Kahler J) (hb : F.HasBK J)
    (hd : Module.finrank ℝ E = 4) (ht : t ≤ 0) :
    (integratedScalar F t)^2 - 2 * totalVolume F t * integratedDensity F t =
      (integratedScalar F 0)^2 - 2 * totalVolume F 0 * integratedDensity F 0 := by
  obtain ⟨h₁,h₂⟩ := volume_polynomial hk hb hd ht
  rw [h₁,h₂,integrated_density_constant hk hb hd ht]
  ring

end AncientKRF.TwoPlanes
end
