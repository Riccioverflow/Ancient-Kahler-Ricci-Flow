import KRFRank.DensityTime
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricJointSmoothness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.DirichletEnergy
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport

/-! # Joint smoothness of the Ricci density on the open past -/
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

omit [BoundarylessManifold I M] in
theorem norm_joint (F : AncientFlow I M) :
    ContMDiffOn (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞
      (fun p : ℝ × M => ricciNorm F.S p.1 p.2) (Iio 0 ×ˢ univ) := by
  have hg := fun α i j => F.onPast.smoothMetric.chartGramMatrix_contDiffOn
    (Set.Subset.rfl) α i j
  apply normSq0S_jointContMDiffOn F.S.metric (s := 2) (fun s y => F.S.ricci s y) hg
  intro x K t ht
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  have hh := (hg x (K 0) (K 1)).contMDiffAt (x := (t,x)) (prod_mem_nhds
    (isOpen_Iio.mem_nhds ht) ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds hx))
  have hd := DifferentialGeometry.timeDeriv_smoothAt (m := ∞) (n := ∞) hh (by simp)
  apply ContMDiffAt.contMDiffWithinAt
  refine ((contMDiffAt_const (c := (-1/2:ℝ))).mul hd).congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds (Iio_mem_nhds (show t < 0 from ht))
    (univ_mem : (univ : Set M) ∈ 𝓝 x)] with p hp
  have hp' : p.1 < 0 := hp.1
  let v := fun i => chartBasisVecFiber (I := I) x (K i) p.2
  have he : v = vec2 (I := I) (v 0) (v 1) := by funext i; fin_cases i <;> rfl
  have h := ((F.equation p.1 hp'.le p.2 (v 0) (v 1)).hasDerivAt (Iic_mem_nhds hp')).deriv
  change metricRicciAt (F.S.metric p.1) p.2 v =
    -1/2 * deriv (fun s => (F.S.metric s).inner p.2 (v 0) (v 1)) p.1
  rw [h]
  conv_lhs => rw [he]
  ring

omit [BoundarylessManifold I M] in
theorem density_joint (F : AncientFlow I M) :
    ContMDiffOn (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞
      (fun p : ℝ × M => productDensity F p.1 p.2) (Iio 0 ×ˢ univ) := by
  have hr : ContMDiffOn (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞
      (fun p : ℝ × M => F.S.scalar p.1 p.2) (Iio 0 ×ˢ univ) := scalar_joint F.S F.onPast
  exact (hr.pow 2).sub (contMDiffOn_const.mul (norm_joint F))

end AncientKRF.TwoPlanes
end
