import KRFPropagation.Variation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Asymptotic

/-! # An explicit lower bound for all poles and scales from the original noncollapse -/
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

variable [ConnectedSpace M]

def lowerConstant (n : ℕ) (κ K : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal κ * (ENNReal.ofReal K⁻¹)^n) *
    ENNReal.ofReal (perelmanDensityPrefactor n 1 * Real.exp (-(K^2+(K⁻¹)^2/4)))

theorem constant_pos (n : ℕ) (hc : 0 < κ) (hk : 0 < K) :
    0 < lowerConstant n κ K :=
  by
    unfold lowerConstant
    have hp := prefactor_pos n (one_pos : (0:ℝ) < 1)
    positivity

/-- The test radius is 1/K in the metric g(b−T)/T. In particular the
lower constant works simultaneously for all space-time poles. -/
theorem explicit_lower (h : F.KappaSolution J κ) (k : Propagation.Cap F K) (hk : 0 < K)
    (hb : b ≤ 0) (ht : 0 < T) (p : M) :
    lowerConstant (Module.finrank ℝ E) κ K ≤ redVolume F.S b p T := by
  let g := slice F b ht
  let μ := riemannianVolumeMeasure I M g
  let B := riemannianBallOf g p K⁻¹
  let L := K^2+(K⁻¹)^2/4
  let n := Module.finrank ℝ E
  let w := ENNReal.ofReal (perelmanDensityPrefactor n 1 * Real.exp (-L))
  let f := fun y => redLength F.S b p y T
  let W := fun y => ENNReal.ofReal (perelmanDensity n 1 f y)
  have hn := (sub_le_self b ht.le).trans hb
  have hnc : SliceNoncollapsed g κ :=
    (noncollapse_scale_iff _ (inv_pos.mpr ht) κ).mpr (h.nc _ hn)
  have hR (y : M) (_ : y ∈ B) : metricScalarAt g y ≤ 1/(K⁻¹)^2 := by
    rw [show g = scaleMetric _ (inv_pos.mpr ht) (F.S.metric (b-T)) from rfl,
      scalar_scale,inv_inv,inv_pow,one_div,inv_inv]
    change T * F.S.scalar (b-T) y ≤ K^2
    have hq := k _ hn y
    rw [Propagation.clock_sq hn] at hq
    have hu := (le_div_iff₀ (by linarith : 0 < 1-(b-T))).mp hq
    linarith only [hu,mul_nonneg (by linarith : 0 ≤ 1-b) (h.curvature hn y).1]
  have hv := hnc.2 p _ (inv_pos.mpr hk) hR
  have hB : MeasurableSet B :=
    (isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist g p)
      continuous_const).measurableSet
  have lower : ∀ᵐ y ∂μ.restrict B, w ≤ W y := by
    apply ae_restrict_of_forall_mem hB
    intro y hy
    have hd := (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g p y)).mp
      (show riemannianEDistOf g p y < ENNReal.ofReal K⁻¹ from hy)
    have hu : f y ≤ L := (normalized_upper h k hb ht p y).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ ENNReal.toReal_nonneg hd.le 2) (by norm_num : (0:ℝ) ≤ 4)))
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg hu)) (prefactor_pos n one_pos).le)
  have he : redVolume F.S b p T = ∫⁻ y, W y ∂μ := by
    have he' := LGeometry.ReducedVolume.intrinsicReducedVolume_eq_lintegral_perelmanDensity_scaled
      F.S b p ht one_pos
    rw [mul_one] at he'
    exact he'
  rw [he]
  calc
    _ ≤ μ B * w := mul_le_mul_of_nonneg_right hv bot_le
    _ = ∫⁻ _ in B, w ∂μ := by rw [setLIntegral_const,mul_comm]
    _ ≤ ∫⁻ y in B, W y ∂μ := lintegral_mono_ae lower
    _ ≤ ∫⁻ y, W y ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl

theorem asymptotic_lower (h : F.KappaSolution J κ) (k : Propagation.Cap F K) (hk : 0 < K)
    (hb : b ≤ 0) (p : M) :
    lowerConstant (Module.finrank ℝ E) κ K ≤ asymptoticReducedVolume F.S b p :=
  le_iInf fun t : Set.Ioi (0:ℝ) => explicit_lower h k hk hb t.property p

end AncientKRF.Reduced

