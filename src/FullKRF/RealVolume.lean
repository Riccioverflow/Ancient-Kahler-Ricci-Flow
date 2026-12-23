import FullKRF.RealCost

/-! # Reduced-volume monotonicity up to the terminal pole time
Adapted from H03 KRFPropagation.{Variation,Regular,Sandwich}.
-/

noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.RealReduced
open AncientKRF.Reduced
set_option maxHeartbeats 1700000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {κ b K a d T : ℝ} {γ : ℝ → M}

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.RicciFlow.Entropy
open Harnack.Height
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩


omit [BoundarylessManifold I M] in
theorem inner_mono (h : RealControl F) (x : M) (v : TangentSpace I x) :
    AntitoneOn (fun t => (F.S.metric t).inner x v v) (Iic 0) := by
  intro s _ t ht hst
  have h0 := coefficient h ht (Real.sqrt (t-s)) x v
  rwa [Real.sq_sqrt (sub_nonneg.mpr hst),sub_sub_cancel] at h0

omit [BoundarylessManifold I M] in
theorem volume_mono (h : RealControl F) (hab : a ≤ b) (hb : b ≤ 0) :
    riemannianVolumeMeasure I M (F.S.metric b) ≤ riemannianVolumeMeasure I M (F.S.metric a) := by
  have hcomp := volumeMeasure_le (F.S.metric a) (F.S.metric b) one_pos
    (fun x v => by rw [one_mul]; exact inner_mono h x v (hab.trans hb) hb hab)
  simpa only [one_pow,Real.sqrt_one,ENNReal.ofReal_one,one_smul] using hcomp

variable [ConnectedSpace M]

/-- Spatial measurability holds even if the pole is the final time. -/
theorem measurable_length (h : RealControl F) (hb : b ≤ 0) (ht : 0 < T)
    (p : M) : Measurable (fun y => redLength F.S b p y T) := by
  have hc := upperSemicontinuous_lCost_of_scalar_nonneg F.S F.onPast ht p
    (T := b) isOpen_univ (subset_univ _) (fun s _ => (sub_le_self _ (sq_nonneg s)).trans hb)
    (fun _ hs x => (h.scalar ((sub_le_self _ hs.1).trans hb) x))
  exact hc.measurable.div_const _

variable [NeZero (Module.finrank ℝ E)]

theorem lcost_pole_continuity (h : RealControl F) (hb : b ≤ 0) (ht : 0 < T)
    (p y : M) : ContinuousWithinAt (fun a => lCost F.S a p y T) (Iic b) b := by
  obtain ⟨L,hL,hU⟩ := curvature_sq h.bounded
  obtain ⟨C,hC,hR⟩ := exists_scalar_time_lipschitz_bound_of_complete_ancient_bounded_curvature
    F.S F.onPast (b := 0) rfl rfl hL F.complete hU
  have hn (s : ℝ) (hs : s ≤ 0) (z : M) := (h.scalar hs z)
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

theorem density_pole_continuity (h : RealControl F) (hb : b ≤ 0) (ht : 0 < T)
    (p y : M) : ContinuousWithinAt (fun a => redDensity F.S a p y T) (Iic b) b := by
  have hc := lcost_pole_continuity h hb ht p y
  unfold redDensity redLength
  exact Real.continuous_exp.continuousAt.comp_continuousWithinAt
    ((((hc.div_const (2*Real.sqrt T)).neg).sub_const _).sub_const _)

end AncientKRF.RealReduced
end

noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.RealReduced
open AncientKRF.Reduced
set_option maxHeartbeats 1700000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {κ b K a d T : ℝ} {γ : ℝ → M}

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.RicciFlow.Entropy
open Harnack.Height
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩


variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

omit [NeZero (Module.finrank ℝ E)] in
theorem measurable_weight (h : RealControl F) (hb : b ≤ 0) (ht : 0 < T)
    (p : M) : Measurable (fun y => ENNReal.ofReal (redDensity F.S b p y T)) := by
  unfold redDensity
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((((measurable_length h hb ht p).neg).sub_const _).sub_const _))

/-- Fatou on the fixed slice b−T suffices. The clamp in the definition of
the integrand is used solely to get a measurable family for every index. -/
theorem volume_le_one (h : RealControl F) (hb : b ≤ 0) (p : M) (ht : 0 < T) :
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

end AncientKRF.RealReduced
end

noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.RealReduced
open AncientKRF.Reduced
set_option maxHeartbeats 1700000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {κ b K a d T : ℝ} {γ : ℝ → M}

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.RicciFlow.Entropy
open Harnack.Height
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩


variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

/-- At a fixed scale, moving the pole a small amount to the past increases
the density by at most an explicit exponential factor. The factor is global
in space. This estimate is used only at fixed T. -/
theorem weight_control (h : RealControl F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b T : ℝ}, a ≤ b → b ≤ 0 → 0 < T →
      ∀ p y, redDensity F.S a p y T ≤
        Real.exp (T*C*(b-a)) * redDensity F.S b p y T := by
  obtain ⟨L,hL,hU⟩ := curvature_sq h.bounded
  obtain ⟨C,hC,hd⟩ := DifferentialGeometry.RicciFlow.exists_scalar_time_lipschitz_bound_of_complete_ancient_bounded_curvature
    F.S F.onPast (b := 0) rfl rfl hL F.complete hU
  refine ⟨C,hC,?_⟩
  intro a b T ha hb ht p y
  have hl := lCost_le_add_of_metric_antitone_of_scalar_time_lipschitz F.S F.onPast
    (b := 0) rfl hC (inner_mono h) hd (fun _ hu z => (h.scalar hu z))
    ha hb ht p y
  have hh : redLength F.S b p y T - redLength F.S a p y T ≤ T*C*(b-a) := by
    rw [redLength,redLength,← sub_div,div_le_iff₀ (by positivity)]
    have he : T*C*(b-a)*(2*Real.sqrt T) = 2*Real.sqrt T^3*C*(b-a) := by
      calc
        _ = 2*Real.sqrt T*T*C*(b-a) := by ring
        _ = 2*Real.sqrt T*(Real.sqrt T)^2*C*(b-a) := by rw [Real.sq_sqrt ht.le]
        _ = _ := by ring
    rw [he]
    linarith only [hl]
  rw [redDensity,redDensity,← Real.exp_add,Real.exp_le_exp]
  linarith only [hh]

theorem volume_left (h : RealControl F) (hb : b ≤ 0) (ht : 0 < T)
    (p : M) : Tendsto (fun a => redVolume F.S a p T) (𝓝[<] b)
      (𝓝 (redVolume F.S b p T)) := by
  let μ := riemannianVolumeMeasure I M (F.S.metric (b-T))
  let ν := fun a => riemannianVolumeMeasure I M (F.S.metric (a-T))
  let W := fun a y => ENNReal.ofReal (redDensity F.S a p y T)
  obtain ⟨C,hC,hW⟩ := weight_control h
  let bound := fun y => ENNReal.ofReal (Real.exp (T*C)) * W b y
  have hM : ∀ᶠ a in 𝓝[<] b, Measurable (W a) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact measurable_weight h ((show a < b from ha).le.trans hb) ht p
  have hB : ∀ᶠ a in 𝓝[<] b, ∀ᵐ y ∂μ, W a y ≤ bound y := by
    have hne : b-1 < b := by linarith
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hne)]
      with a ha ha'
    refine ae_of_all _ (fun y => ?_)
    dsimp only [bound,W]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    apply (hW (show a < b from ha).le hb ht p y).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (mul_nonneg ht.le hC)
      (by linarith only [show b-1 < a from ha']))
  have hF : ∫⁻ y, bound y ∂μ ≠ (⊤:ℝ≥0∞) := by
    unfold bound
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (volume_le_one h hb p ht))
  have hp : ∀ᵐ y ∂μ, Tendsto (fun a => W a y) (𝓝[<] b) (𝓝 (W b y)) :=
    ae_of_all _ (fun y => ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((density_pole_continuity h hb ht p y).mono Iio_subset_Iic_self))
  obtain ⟨D,hD⟩ := volume_reverse h.bounded
  let c := fun a : ℝ => ENNReal.ofReal
    (Real.sqrt (Real.exp (D*(b-a)) ^ Module.finrank ℝ E))
  have hc : Tendsto c (𝓝[<] b) (𝓝 1) := by
    have he : Continuous c := by
      exact ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).pow _))
    have hz : c b = 1 := by simp [c]
    rw [← hz]
    exact he.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hv := (sub_le_self b ht.le).trans hb
  have hu : ∀ᶠ a in 𝓝[<] b, μ ≤ ν a := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact volume_mono h (sub_le_sub_right (show a < b from ha).le T) hv
  have hw : ∀ᶠ a in 𝓝[<] b, ν a ≤ c a • μ := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hh := hD (a-T) (b-T) (sub_le_sub_right (show a < b from ha).le T) hv
    rw [show b-T-(a-T) = b-a by ring] at hh
    exact hh
  exact tendsto_lintegral_of_dominated_convergence_of_measure_sandwich
    bound hM hB hF hp hc hu hw

/-- No antitonicity of the scalar in time is needed. -/
theorem volume_antitone (h : RealControl F) (hb : b ≤ 0) (p : M) :
    AntitoneOn (redVolume F.S b p) (Ioi 0) := by
  intro t ht u hu htu
  apply le_of_tendsto_of_tendsto (volume_left h hb hu p) (volume_left h hb ht p)
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact regular_antitone h.bounded ((show a < b from ha).trans_le hb) p ht hu htu

theorem volume_limit (h : RealControl F) (hb : b ≤ 0) (p : M) :
    Tendsto (redVolume F.S b p) atTop (𝓝 (asymptoticReducedVolume F.S b p)) :=
  redVolume_tendsto_atTop_of_antitone F.S b p (volume_antitone h hb p)

/-- Convergence on every fixed window of positive backward scales,
with constants uniform over the scale factor in the window. -/
theorem volume_window (h : RealControl F) (hb : b ≤ 0) (p : M)
    {u : ℝ} (hu : 0 < u) {V : Set ℝ≥0∞} (hV : V ∈ 𝓝 (asymptoticReducedVolume F.S b p)) :
    ∀ᶠ T : ℝ in atTop, ∀ s ≥ u, redVolume F.S b p (T*s) ∈ V := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp ((volume_limit h hb p).eventually hV)
  filter_upwards [eventually_ge_atTop (A/u),eventually_ge_atTop (0:ℝ)] with T h1 h2
  intro s hs
  exact hA _ (((div_le_iff₀ hu).mp h1).trans (mul_le_mul_of_nonneg_left hs h2))

end AncientKRF.RealReduced
end
