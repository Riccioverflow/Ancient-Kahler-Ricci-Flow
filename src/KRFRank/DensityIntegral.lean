import KRFRank.FlowIntegral
import KRFRank.DensitySmooth

/-! # Conservation of the integral of R² − 2 |Ric|² along a compact Kähler surface flow -/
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

local instance conservedMeasurable : MeasurableSpace M := borel M
local instance conservedBorel : BorelSpace M := ⟨rfl⟩

variable [SigmaCompactSpace M] {F : AncientFlow I M} {t : ℝ}

variable [CompactSpace M]

theorem integrated_density_time (hk : F.Kahler J) (hb : F.HasBK J)
    (hd : Module.finrank ℝ E = 4) (ht : t < 0) :
    HasDerivAt (integratedDensity F) 0 t := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  have h := Evolution.compact_ricciFlow_volumeVariation_on_regular F.S F.onPast (productDensity F)
    ((density_joint F).of_le (by decide)) (t := t) ht
  refine h.congr_deriv ?_
  let g := F.S.metric t
  let V := ricDriftVec g (metricScalar_smooth g)
  have he : (∫ x, (-4:ℝ) * divergenceG g V x ∂riemannianVolumeMeasure I M g) = 0 := by
    rw [integral_const_mul,integral_divergence_eq_zero_of_compact,mul_zero]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [(density_time_div (F := F) ht (hk t ht.le) (hb t ht.le x) hd).deriv]
  change F.S.scalar t x * productDensity F t x - 4 * divergenceG g V x -
    F.S.scalar t x * productDensity F t x = -4 * divergenceG g V x
  ring

theorem integrated_density_constant (hk : F.Kahler J) (hb : F.HasBK J)
    (hd : Module.finrank ℝ E = 4) (ht : t ≤ 0) :
    integratedDensity F t = integratedDensity F 0 := by
  have hc : ContinuousOn (integratedDensity F) (Iic 0) :=
    integral_continuous F (productDensity_cont F)
  exact (constant_of_has_deriv_right_zero (hc.mono (show Icc t (0:ℝ) ⊆ Iic 0 from Icc_subset_Iic_self))
    (fun s hs => (integrated_density_time hk hb hd hs.2).hasDerivWithinAt)
    0 (right_mem_Icc.mpr ht)).symm

end AncientKRF.TwoPlanes
end
