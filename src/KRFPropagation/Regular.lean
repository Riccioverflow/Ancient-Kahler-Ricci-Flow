import KRFPropagation.PointDistance
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.UpperBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Monotonicity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Asymptotic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Regular-pole monotonicity and a Fatou bound at the final time -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.Reduced
set_option maxHeartbeats 350000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ b K a d T : ℝ} {γ : ℝ → M}

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.RicciFlow.Entropy
open Harnack.Height
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩


variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

omit [BoundarylessManifold I M] in
theorem regular_le_one (h : F.UniformCurvature) (hb : b < 0) (p : M) (ht : 0 < T) :
    redVolume F.S b p T ≤ 1 := by
  obtain ⟨L,_,hl⟩ := curvature_sq h
  exact redVolume_le_one_of_rm F.S F.onPast b (F.complete b hb.le) p
    (fun _ _ _ => ⟨L^2,fun u hu => hl u (hu.2.trans hb.le)⟩) ht
    (fun _ hu => hu.2.trans_lt hb)

omit [BoundarylessManifold I M] in
theorem regular_antitone (h : F.UniformCurvature) (hb : b < 0) (p : M) :
    AntitoneOn (redVolume F.S b p) (Ioi 0) := by
  obtain ⟨L,_,hl⟩ := curvature_sq h
  intro t ht u _ htu
  exact redVolume_anti_of_rm F.S F.onPast b (F.complete b hb.le) p
    (fun _ _ _ => ⟨L^2,fun r hr => hl r (hr.2.trans hb.le)⟩)
    ht htu (fun _ hr => hr.2.trans_lt hb)

omit [NeZero (Module.finrank ℝ E)] in
theorem measurable_weight (h : F.KappaSolution J κ) (hb : b ≤ 0) (ht : 0 < T)
    (p : M) : Measurable (fun y => ENNReal.ofReal (redDensity F.S b p y T)) := by
  unfold redDensity
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((((measurable_length h hb ht p).neg).sub_const _).sub_const _))

/-- Fatou on the fixed slice b−T suffices. The clamp in the definition of
the integrand is used solely to get a measurable family for every index. -/
theorem volume_le_one (h : F.KappaSolution J κ) (hb : b ≤ 0) (p : M) (ht : 0 < T) :
    redVolume F.S b p T ≤ 1 := by
  let μ := riemannianVolumeMeasure I M (F.S.metric (b-T))
  let w := fun (a : ℝ) (y : M) => ENNReal.ofReal (redDensity F.S (min a b) p y T)
  have hm : ∀ a, Measurable (w a) :=
    fun a => measurable_weight h ((min_le_right a b).trans hb) ht p
  have hw (y : M) : Tendsto (fun a => w a y) (𝓝[<] b)
      (𝓝 (ENNReal.ofReal (redDensity F.S b p y T))) := by
    have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((density_pole_continuity h hb ht p y).mono Iio_subset_Iic_self)
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    simp only [w,Function.comp_apply,min_eq_left (le_of_lt (show a < b from ha))]
  have hbound : ∀ᶠ a in 𝓝[<] b, (∫⁻ y, w a y ∂μ) ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hab : a < b := ha
    have hμ := volume_mono h (sub_le_sub_right hab.le T) ((sub_le_self _ ht.le).trans hb)
    have hw' : (∫⁻ y, w a y ∂μ) ≤ redVolume F.S a p T := by
      unfold redVolume
      simp only [w,min_eq_left hab.le]
      exact lintegral_mono' hμ le_rfl
    exact hw'.trans (regular_le_one h.bounded (hab.trans_le hb) p ht)
  calc
    redVolume F.S b p T =
        ∫⁻ y, liminf (fun a => w a y) (𝓝[<] b) ∂μ :=
      lintegral_congr fun y => (hw y).liminf_eq.symm
    _ ≤ liminf (fun a => ∫⁻ y, w a y ∂μ) (𝓝[<] b) := lintegral_liminf_le hm
    _ ≤ liminf (fun _ : ℝ => (1:ℝ≥0∞)) (𝓝[<] b) := liminf_le_liminf hbound
    _ = 1 := tendsto_const_nhds.liminf_eq

end AncientKRF.Reduced
