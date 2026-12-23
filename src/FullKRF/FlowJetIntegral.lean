import FullKRF.CutoffEstimate
import FullKRF.FlowTraceRate
import KRFPast.Inclusive
import DifferentialGeometry.Geometry.Curvature.Components.RiemannComponentRegularity
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportVariation
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity

/-! # Differentiating the weighted jet energies along the flow up to the terminal slice -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic (towerReactionSum)
namespace AncientKRF
namespace Paper
namespace Frequency

set_option maxHeartbeats 1850000
set_option backward.isDefEq.respectTransparency false


open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Metric.TensorInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [I.Boundaryless] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
variable {j : ℕ}
variable (F : AncientFlow I M) (χ : C^∞⟮I, M; ℝ⟯)

open DifferentialGeometry.Analysis.Integration.Measure.Family
local notation "vol" g:arg => riemannianVolumeMeasure (I := I) (M := M) g


def energy (k : ℕ) (t : ℝ) : ℝ := integral (F.S.metric t) χ (nablaKRm04NormSqIntrinsic F.S k t)

def velocity (k : ℕ) (t : ℝ) (x : M) : ℝ :=
  deriv (fun s => nablaKRm04NormSqIntrinsic F.S k s x) t -
    F.S.scalar t x * nablaKRm04NormSqIntrinsic F.S k t x

omit [NeZero (Module.finrank ℝ E)]

theorem jet_joint (k : ℕ) :
    ContMDiffOn (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞
      (fun p : ℝ × M => nablaKRm04NormSqIntrinsic F.S k p.1 p.2) (Iic 0 ×ˢ univ) := by
  have h := covariantRiemannNormSq_contMDiffOn F.S.metric (Iic 0) (uniqueDiffOn_Iic 0)
    (Metric.Family.chartGramMatrix_joint_contMDiffOn F.S.metric (Iic 0) F.smooth) k
  apply h.congr
  intro p _
  unfold nablaKRm04NormSqIntrinsic
  rw [Metric.Family.nablaKRm_eq_iterCov]
  rfl

theorem energy_cont (hχ : HasCompactSupport (χ : M → ℝ)) (k : ℕ) :
    ContinuousOn (energy F χ k) (Iic 0) := by
  apply continuousOn_integral_riemannianVolumeMeasure_of_compact_support
    F.S.metric (fun α i j => F.onPast.smoothMetric.chartGramMatrix_continuousOn_carrier α i j)
    (fun s x => χ x ^ 2 * nablaKRm04NormSqIntrinsic F.S k s x) _ hχ
  · intro s _ x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  · exact (((χ.contMDiff.continuous.comp continuous_snd).pow 2).continuousOn.mul
      (jet_joint F k).continuousOn)

theorem velocity_cont (k : ℕ) {t : ℝ} (ht : t < 0) : Continuous (velocity F k t) := by
  have hs : Continuous (F.S.scalar t) :=
    F.onPast.scalarCont.comp_continuous
      (f := fun y : M => (t,y)) (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht.le,mem_univ x⟩)
  have hu : Continuous (nablaKRm04NormSqIntrinsic F.S k t) :=
    (jet_joint F k).continuousOn.comp_continuous
      (f := fun y : M => (t,y)) (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht.le,mem_univ x⟩)
  refine Continuous.sub ?_ (hs.mul hu)
  apply continuous_iff_continuousAt.mpr
  intro x
  have ha := (jet_joint F k).contMDiffAt (x := (t,x))
    (prod_mem_nhds (Iic_mem_nhds ht) univ_mem)
  have hd : ContMDiffAt (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) 0
      (fun q : ℝ × M => deriv (fun s => nablaKRm04NormSqIntrinsic F.S k s q.2) q.1) (t,x) :=
    DifferentialGeometry.timeDeriv_smoothAt ha (by simp)
  exact hd.continuousAt.comp (f := fun y => (t,y)) (continuousAt_const.prodMk continuousAt_id)

theorem energy_deriv (hχ : HasCompactSupport (χ : M → ℝ)) (k : ℕ) {t : ℝ} (ht : t < 0) :
    HasDerivAt (energy F χ k) (integral (F.S.metric t) χ (velocity F k t)) t := by
  have hg := fun α i j => F.onPast.smoothMetric.chartGramMatrix_contDiffOn
    (Set.Subset.rfl) α i j
  have hf : ContMDiffOn (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞
      (fun p : ℝ × M => χ p.2 ^ 2 * nablaKRm04NormSqIntrinsic F.S k p.1 p.2)
      (Iio 0 ×ˢ univ) :=
    ((χ.contMDiff.comp contMDiff_snd).pow 2).contMDiffOn.mul
      ((jet_joint F k).mono (Set.prod_mono Iio_subset_Iic_self Subset.rfl))
  have hd := hasDerivAt_integral_riemannianMeasureFamily_of_compact_support
    F.S.metric isOpen_Iio hg (fun s x => χ x ^ 2 * nablaKRm04NormSqIntrinsic F.S k s x)
    (hf.of_le (by simp)) hχ (fun _ _ _ hx => by simp [image_eq_zero_of_notMem_tsupport hx])
    (show t ∈ Iio (0:ℝ) from ht)
  apply hd.congr_deriv
  apply integral_congr_ae
  filter_upwards [] with x
  unfold velocity
  rw [trace_identity F.S F.onPast (t := t) ht x,deriv_const_mul_field]
  ring

end Frequency

end Paper
end AncientKRF
end
