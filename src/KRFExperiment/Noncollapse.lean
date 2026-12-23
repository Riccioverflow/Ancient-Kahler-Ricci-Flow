import KRFExperiment.Pinching
import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
import DifferentialGeometry.Geometry.Operator.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# Definition 2.1(ii) on a single slice

The radius ranges over all positive reals. The scalar hypothesis is imposed
on the entire spatial ball. The measure and distance are those of the same
smooth metric. The proof below uses their actual scaling formulae.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

def SliceNoncollapsed (g : SmoothRiemannianMetric I M) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ p : M, ∀ r : ℝ, 0 < r →
    (∀ y ∈ riemannianBallOf g p r, metricScalarAt g y ≤ 1 / r^2) →
    ENNReal.ofReal κ * (ENNReal.ofReal r) ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p r)

omit [T2Space M] [SigmaCompactSpace M] in
theorem scalar_scale (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) (x : M) :
    metricScalarAt (scaleMetric c hc g) x = c⁻¹ * metricScalarAt g x := by
  have ric : metricRicciAt (scaleMetric c hc g) x = metricRicciAt g x := by
    ext v
    simp [metricRicciAt, metricCov, lcConn_scaleMetric]
  rw [metricScalarAt_def, metricScalarAt_def, ric, Operator.metricTracePair0SAt_scaleMetric]

omit [T2Space M] [SigmaCompactSpace M] in
theorem scale_scalar_test (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (p : M) {r : ℝ} (hr : 0 < r) :
    (∀ y ∈ riemannianBallOf (scaleMetric c hc g) p (Real.sqrt c*r),
      metricScalarAt (scaleMetric c hc g) y ≤ 1 / (Real.sqrt c*r)^2) ↔
    (∀ y ∈ riemannianBallOf g p r, metricScalarAt g y ≤ 1 / r^2) := by
  rw [riemannianBallOf_scaleMetric, mul_pow, Real.sq_sqrt hc.le]
  refine forall_congr' fun y => forall_congr' fun _ => ?_
  rw [scalar_scale g hc, ← div_eq_inv_mul, div_le_div_iff₀ hc (by positivity),
      le_div_iff₀ (by positivity)]
  rw [mul_comm c, ← mul_assoc]
  exact mul_le_mul_iff_left₀ hc

omit [CompleteSpace E] in
theorem scale_volume_test (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (p : M) (κ r : ℝ) :
    (ENNReal.ofReal κ * (ENNReal.ofReal (Real.sqrt c*r)) ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure I M (scaleMetric c hc g)
        (riemannianBallOf (scaleMetric c hc g) p (Real.sqrt c*r))) ↔
    (ENNReal.ofReal κ * (ENNReal.ofReal r) ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p r)) := by
  rw [riemannianBallOf_scaleMetric, volume_scale_apply,
    ENNReal.ofReal_mul (Real.sqrt_nonneg c), mul_pow, mul_left_comm]
  exact ENNReal.mul_le_mul_iff_right
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

theorem noncollapse_scale_iff (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (κ : ℝ) : SliceNoncollapsed (scaleMetric c hc g) κ ↔ SliceNoncollapsed g κ := by
  have pos := Real.sqrt_pos.mpr hc
  constructor
  · rintro ⟨hk,h⟩
    refine ⟨hk,fun p r hr bound => (scale_volume_test g hc p κ r).mp ?_⟩
    exact h p _ (mul_pos pos hr) ((scale_scalar_test g hc p hr).mpr bound)
  · rintro ⟨hk,h⟩
    refine ⟨hk,?_⟩
    intro p s hs
    let r := s / Real.sqrt c
    have hr := div_pos hs pos
    have eq : s = Real.sqrt c * r := (mul_div_cancel₀ s pos.ne').symm
    rw [eq, scale_scalar_test g hc p hr, scale_volume_test]
    exact h p r hr

end AncientKRF
end
