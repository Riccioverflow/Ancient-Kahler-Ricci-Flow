import KRFPropagation.Regular
import DifferentialGeometry.Analysis.Integration.Measure.SandwichConvergence

/-! # Continuity and monotonicity including the terminal pole -/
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

/-- At a fixed scale, moving the pole a small amount to the past increases
the density by at most an explicit exponential factor. The factor is global
in space. This estimate is used only at fixed T. -/
theorem weight_control (h : F.KappaSolution J κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b T : ℝ}, a ≤ b → b ≤ 0 → 0 < T →
      ∀ p y, redDensity F.S a p y T ≤
        Real.exp (T*C*(b-a)) * redDensity F.S b p y T := by
  obtain ⟨L,hL,hU⟩ := curvature_sq h.bounded
  obtain ⟨C,hC,hd⟩ := DifferentialGeometry.RicciFlow.exists_scalar_time_lipschitz_bound_of_complete_ancient_bounded_curvature
    F.S F.onPast (b := 0) rfl rfl hL F.complete hU
  refine ⟨C,hC,?_⟩
  intro a b T ha hb ht p y
  have hl := lCost_le_add_of_metric_antitone_of_scalar_time_lipschitz F.S F.onPast
    (b := 0) rfl hC (inner_mono h) hd (fun _ hu z => (h.curvature hu z).1)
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

theorem volume_left (h : F.KappaSolution J κ) (hb : b ≤ 0) (ht : 0 < T)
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
theorem volume_antitone (h : F.KappaSolution J κ) (hb : b ≤ 0) (p : M) :
    AntitoneOn (redVolume F.S b p) (Ioi 0) := by
  intro t ht u hu htu
  apply le_of_tendsto_of_tendsto (volume_left h hb hu p) (volume_left h hb ht p)
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact regular_antitone h.bounded ((show a < b from ha).trans_le hb) p ht hu htu

theorem volume_limit (h : F.KappaSolution J κ) (hb : b ≤ 0) (p : M) :
    Tendsto (redVolume F.S b p) atTop (𝓝 (asymptoticReducedVolume F.S b p)) :=
  redVolume_tendsto_atTop_of_antitone F.S b p (volume_antitone h hb p)

/-- Convergence on every fixed window of positive backward scales,
with constants uniform over the scale factor in the window. -/
theorem volume_window (h : F.KappaSolution J κ) (hb : b ≤ 0) (p : M)
    {u : ℝ} (hu : 0 < u) {V : Set ℝ≥0∞} (hV : V ∈ 𝓝 (asymptoticReducedVolume F.S b p)) :
    ∀ᶠ T : ℝ in atTop, ∀ s ≥ u, redVolume F.S b p (T*s) ∈ V := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp ((volume_limit h hb p).eventually hV)
  filter_upwards [eventually_ge_atTop (A/u),eventually_ge_atTop (0:ℝ)] with T h1 h2
  intro s hs
  exact hA _ (((div_le_iff₀ hu).mp h1).trans (mul_le_mul_of_nonneg_left hs h2))

end AncientKRF.Reduced
