import KRFRank.DensityContinuous
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.VolumeVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport

/-! # Time derivatives of volume and total scalar curvature over the compact ancient flow -/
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
  [IsManifold I ∞ M] [T2Space M]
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
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open MeasureTheory

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

variable [SigmaCompactSpace M] {F : AncientFlow I M} {t : ℝ}

def flowIntegral (F : AncientFlow I M) (f : ℝ → M → ℝ) (s : ℝ) : ℝ :=
  ∫ x, f s x ∂riemannianVolumeMeasure I M (F.S.metric s)

def integratedDensity (F : AncientFlow I M) := flowIntegral F (productDensity F)
def integratedScalar (F : AncientFlow I M) := flowIntegral F F.S.scalar
def totalVolume (F : AncientFlow I M) := flowIntegral F (fun _ _ => 1)

variable [CompactSpace M]

theorem integral_continuous (F : AncientFlow I M) {f : ℝ → M → ℝ}
    (hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (Iic 0 ×ˢ univ)) :
    ContinuousOn (flowIntegral F f) (Iic 0) := by
  apply DifferentialGeometry.Analysis.Integration.Measure.Family.continuousOn_integral_riemannianVolumeMeasure_of_compact_support
    F.S.metric (fun α i j => F.onPast.smoothMetric.chartGramMatrix_continuousOn_carrier α i j)
    f hf isCompact_univ
  simp

theorem volume_time (F : AncientFlow I M) (ht : t < 0) :
    HasDerivAt (totalVolume F) (-integratedScalar F t) t := by
  have h := Evolution.compact_ricciFlow_volumeVariation_on_regular F.S F.onPast
    (fun _ _ => 1) contMDiffOn_const (t := t) ht
  refine h.congr_deriv ?_
  simp only [deriv_const,mul_one,zero_sub,integral_neg]
  rfl

theorem scalar_integrable (F : AncientFlow I M) (ht : t ≤ 0) :
    Integrable (F.S.scalar t) (riemannianVolumeMeasure I M (F.S.metric t)) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M (F.S.metric t)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hc : Continuous (F.S.scalar t) :=
    F.onPast.scalarCont.comp_continuous
      (f := fun y : M => (t,y)) (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht,mem_univ x⟩)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem density_integrable (F : AncientFlow I M) (ht : t ≤ 0) :
    Integrable (productDensity F t) (riemannianVolumeMeasure I M (F.S.metric t)) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M (F.S.metric t)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hc : Continuous (productDensity F t) :=
    (productDensity_cont F).comp_continuous
      (f := fun y : M => (t,y)) (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht,mem_univ x⟩)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [IsManifold I 1 M]

theorem total_scalar_time (F : AncientFlow I M) (ht : t < 0) :
    HasDerivAt (integratedScalar F) (-integratedDensity F t) t := by
  have h := Evolution.compact_ricciFlow_volumeVariation_on_regular F.S F.onPast F.S.scalar
    ((scalar_joint F.S F.onPast).of_le (by decide)) (t := t) ht
  refine h.congr_deriv ?_
  let g := F.S.metric t
  let R : C^∞⟮I, M; ℝ⟯ := ⟨F.S.scalar t,scalarSmoothOfSolution F.S t⟩
  let μ := riemannianVolumeMeasure I M g
  let W := gradG g R
  have hr : Integrable (divergenceG g W) μ := by
    let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
    exact (DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.divergence_g_contMDiff g W).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hw : (∫ x, divergenceG g W x - productDensity F t x ∂μ) = -integratedDensity F t := by
    rw [integral_sub hr (density_integrable F ht.le),integral_divergence_eq_zero_of_compact,zero_sub]
    rfl
  refine Eq.trans ?_ hw
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have hs : HasDerivAt (fun s => F.S.scalar s x)
      (Family.laplacianAt (flowG F.S) t (F.S.scalar t) x + 2 * ricciNorm F.S t x) t :=
    (scalar_curvature_evolution F.S F.onPast ⟨t,ht⟩ x).hasDerivAt (Iic_mem_nhds ht)
  dsimp only
  rw [hs.deriv,laplacianAt_eq_delta _ _ (scalarSmoothOfSolution F.S t) rfl]
  change ΔG g R x + 2 * ricciNorm F.S t x - F.S.scalar t x * F.S.scalar t x =
    ΔG g R x - ((F.S.scalar t x)^2 - 2 * ricciNorm F.S t x)
  ring

end AncientKRF.TwoPlanes
end
