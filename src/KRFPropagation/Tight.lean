import KRFPropagation.Explicit
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.GaussianTail

/-! # Uniform tightness of the reduced measures on the normalized slices -/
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


def weight (F : AncientFlow I M) (b : ℝ) (p : M) (T : ℝ) : M → ℝ≥0∞ :=
  fun y => ENNReal.ofReal (perelmanDensity (Module.finrank ℝ E) 1
    (fun z => redLength F.S b p z T) y)

omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem weight_total (F : AncientFlow I M) (b : ℝ) (p : M) (ht : 0 < T) :
    (∫⁻ y, weight F b p T y ∂riemannianVolumeMeasure I M (slice F b ht)) =
      redVolume F.S b p T := by
  have hh := LGeometry.ReducedVolume.intrinsicReducedVolume_eq_lintegral_perelmanDensity_scaled
    F.S b p ht one_pos
  rw [mul_one] at hh
  exact hh.symm

variable [ConnectedSpace M]

theorem weight_measurable (h : F.KappaSolution J κ) (hb : b ≤ 0) (ht : 0 < T)
    (p : M) : Measurable (weight F b p T) := by
  unfold weight perelmanDensity
  exact ENNReal.measurable_ofReal.comp
    (measurable_const.mul (Real.measurable_exp.comp (measurable_length h hb ht p).neg))

theorem weight_bounded (h : F.KappaSolution J κ) (hb : b ≤ 0) (ht : 0 < T)
    (p y : M) :
    weight F b p T y ≤ ENNReal.ofReal (perelmanDensityPrefactor (Module.finrank ℝ E) 1) := by
  have hn := (div_nonneg (sq_nonneg _) (by positivity)).trans (distance_lower h hb ht p y)
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_of_le_one_right (prefactor_pos _ one_pos).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hn))

/-- One compact exhaustion radius works for every pole and every scale.
Both the ball and the measure are for g(b−T)/T. -/
theorem tight (h : F.KappaSolution J κ) (k : Propagation.Cap F K) (hk : 0 < K)
    (hdim : 2 ≤ Module.finrank ℝ E) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ b ≤ (0:ℝ), ∀ (T : ℝ) (ht : 0 < T) (p : M),
      (∫⁻ y in (riemannianBallOf (slice F b ht) p R)ᶜ, weight F b p T y
        ∂riemannianVolumeMeasure I M (slice F b ht)) < ε := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨N,hN⟩ :=
    exists_uniform_exp_neg_tail_bound_of_quadratic_lower_bound (I := I) (M := M)
      (B := (distortion (Module.finrank ℝ E) K)^2/4)
      (by norm_num : (0:ℝ) < 1/8) (prefactor_pos (Module.finrank ℝ E) one_pos).le hε
  refine ⟨N,fun b hb T ht p => ?_⟩
  have he : (riemannianBallOf (slice F b ht) p (N:ℝ))ᶜ =
      {y | (N:ℝ) ≤ (riemannianEDistOf (slice F b ht) p y).toReal} := by
    ext y
    change (¬ riemannianEDistOf (slice F b ht) p y < ENNReal.ofReal N) ↔ _
    exact (not_congr (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _))).trans not_lt
  rw [he]
  exact hN _ (slice_complete F hb ht) (slice_ricci h hb ht) p
    (fun y => redLength F.S b p y T) (quadratic_lower h k hk hdim hb ht p)

end AncientKRF.Reduced
