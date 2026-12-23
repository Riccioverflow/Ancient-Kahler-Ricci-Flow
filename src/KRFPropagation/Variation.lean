import KRFPropagation.Scaled
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.AncientScalarTimeControl
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.BaseTimeSemicontinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Scaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedDensityMeasurability

/-! # Varying the pole time on a closed ancient solution -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.Reduced
set_option maxHeartbeats 900000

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


omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem curvature_sq (h : F.UniformCurvature) :
    ∃ L > (0:ℝ), ∀ u ≤ (0:ℝ), ∀ x : M,
    normSq0S (F.S.metric u) x 4 (F.S.rm04 u x) ≤ L^2 := by
  obtain ⟨N,_,hN⟩ := h
  refine ⟨|N|+1,by positivity,fun u hu x => ?_⟩
  have hle := (hN _ hu x).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt (normSq0S_nonneg _ _ _ _)] at hsq
  exact hsq

theorem inner_mono (h : F.KappaSolution J κ) (x : M) (v : TangentSpace I x) :
    AntitoneOn (fun t => (F.S.metric t).inner x v v) (Iic 0) := by
  intro s _ t ht hst
  have h0 := coefficient h ht (Real.sqrt (t-s)) x v
  rwa [Real.sq_sqrt (sub_nonneg.mpr hst),sub_sub_cancel] at h0

theorem volume_mono (h : F.KappaSolution J κ) (hab : a ≤ b) (hb : b ≤ 0) :
    riemannianVolumeMeasure I M (F.S.metric b) ≤ riemannianVolumeMeasure I M (F.S.metric a) := by
  have hcomp := volumeMeasure_le (F.S.metric a) (F.S.metric b) one_pos
    (fun x v => by rw [one_mul]; exact inner_mono h x v (hab.trans hb) hb hab)
  simpa only [one_pow,Real.sqrt_one,ENNReal.ofReal_one,one_smul] using hcomp

omit [BoundarylessManifold I M] in
theorem volume_reverse (h : F.UniformCurvature) :
    ∃ C : ℝ, ∀ a b : ℝ, a ≤ b → b ≤ 0 →
      riemannianVolumeMeasure I M (F.S.metric a) ≤
        ENNReal.ofReal (Real.sqrt (Real.exp (C*(b-a)) ^ Module.finrank ℝ E)) •
          riemannianVolumeMeasure I M (F.S.metric b) := by
  obtain ⟨L,_,hL⟩ := curvature_sq h
  refine ⟨2*(Module.finrank ℝ E : ℝ)^2*Real.sqrt (L^2), fun a b hab hb => ?_⟩
  apply volumeMeasure_le _ _ (Real.exp_pos _)
  intro x v
  have hc := (metric_inner_exp_bounds_of_curvature_bound F.S F.onPast
    (a := a) (b := b) (s := a) (t := b)
    (fun _ hi => hi.2.trans hb) (fun _ hi => hi.2.trans_le hb) x
    (fun u hu => hL u (hu.2.trans hb) x) ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ v).2
  rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hab)] at hc

variable [ConnectedSpace M]

/-- Spatial measurability holds even if the pole is the final time. -/
theorem measurable_length (h : F.KappaSolution J κ) (hb : b ≤ 0) (ht : 0 < T)
    (p : M) : Measurable (fun y => redLength F.S b p y T) := by
  have hc := upperSemicontinuous_lCost_of_scalar_nonneg F.S F.onPast ht p
    (T := b) isOpen_univ (subset_univ _) (fun s _ => (sub_le_self _ (sq_nonneg s)).trans hb)
    (fun _ hs x => (h.curvature ((sub_le_self _ hs.1).trans hb) x).1)
  exact hc.measurable.div_const _

variable [NeZero (Module.finrank ℝ E)]

theorem lcost_pole_continuity (h : F.KappaSolution J κ) (hb : b ≤ 0) (ht : 0 < T)
    (p y : M) : ContinuousWithinAt (fun a => lCost F.S a p y T) (Iic b) b := by
  obtain ⟨L,hL,hU⟩ := curvature_sq h.bounded
  obtain ⟨C,hC,hR⟩ := exists_scalar_time_lipschitz_bound_of_complete_ancient_bounded_curvature
    F.S F.onPast (b := 0) rfl rfl hL F.complete hU
  have hn (s : ℝ) (hs : s ≤ 0) (z : M) := (h.curvature hs z).1
  refine continuousWithinAt_iff_lower_upperSemicontinuousWithinAt.mpr ⟨?_,?_⟩
  · intro r hr
    let f := fun a : ℝ => lCost F.S b p y T - 2 * Real.sqrt T ^ 3 * C * (b-a)
    have hc : Continuous f := by unfold f; fun_prop
    have hf : r < f b := by simpa only [f,sub_self,mul_zero,sub_zero] using hr
    have he : ∀ᶠ a in 𝓝[≤] b, r < f a :=
      (hc.continuousAt.eventually (Ioi_mem_nhds hf)).filter_mono nhdsWithin_le_nhds
    filter_upwards [he,self_mem_nhdsWithin] with a hra ha
    have hl := lCost_le_add_of_metric_antitone_of_scalar_time_lipschitz F.S F.onPast
      (b := 0) rfl hC (inner_mono h) hR hn (show a ≤ b from ha) hb ht p y
    unfold f at hra
    linarith only [hra,hl]
  · exact lCost_upperSemicontinuousWithinAt_of_scalar_nonneg F.S F.onPast
      (fun {_ _} hg hf => hf.trans hg) hn hb ht p y

theorem density_pole_continuity (h : F.KappaSolution J κ) (hb : b ≤ 0) (ht : 0 < T)
    (p y : M) : ContinuousWithinAt (fun a => redDensity F.S a p y T) (Iic b) b := by
  have hc := lcost_pole_continuity h hb ht p y
  unfold redDensity redLength
  exact Real.continuous_exp.continuousAt.comp_continuousWithinAt
    ((((hc.div_const (2*Real.sqrt T)).neg).sub_const _).sub_const _)

end AncientKRF.Reduced
