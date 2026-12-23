import KRFExperiment.Noncollapse
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Measure.ProductMetric
import DifferentialGeometry.Analysis.Integration.Measure.MeasureCast
import DifferentialGeometry.Geometry.Curvature.Product

/-! # Volumes and the scalar test for balls in the product, Theorem 3.3 -/

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.VectorField

namespace AncientKRF.Factor
set_option maxHeartbeats 1600000

variable {E F H K M X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X] [T2Space X] [SigmaCompactSpace X]

open MeasureTheory DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ENNReal

/-- The volume of an open metric ball, without installing a metric on the carrier. -/
def vol (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) : ℝ≥0∞ :=
  riemannianVolumeMeasure I M g (riemannianBallOf g p r)

private local instance measM : MeasurableSpace M := borel M
private local instance borelM : BorelSpace M := ⟨rfl⟩
private local instance measX : MeasurableSpace X := borel X
private local instance borelX : BorelSpace X := ⟨rfl⟩

theorem product_ball (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J X)
    (p : M) (q : X) (r : ℝ) :
    vol (g.prod h) (p,q) r ≤ vol g p r * vol h q r := by
  let : SecondCountableTopology K := J.secondCountableTopology
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact K X
  have hsub : riemannianBallOf (g.prod h) (p,q) r ⊆
      riemannianBallOf g p r ×ˢ riemannianBallOf h q r := fun y hy =>
    ⟨lt_of_le_of_lt (riemannianEDistOf_fst_le_prod g h (p,q) y) hy,
      lt_of_le_of_lt (riemannianEDistOf_snd_le_prod g h (p,q) y) hy⟩
  let _ := riemannianVolumeMeasure_sigmaFinite h
  unfold vol
  refine (measure_mono hsub).trans_eq ?_
  rw [DifferentialGeometry.Geometry.Measure.ProductMetric.riemannianVolumeMeasure_prod,
    DifferentialGeometry.Analysis.Integration.Measure.measure_cast_apply
      (BorelSpace.measurable_eq (α := M × X)),
    MeasureTheory.Measure.prod_prod]

/-- Cancel the Bishop upper bound of the other factor. -/
theorem cancel_factor {a b : ℕ} {κ W r : ℝ} {U V : ℝ≥0∞}
    (hκ : 0 < κ) (hW : 0 < W) (hr : 0 < r)
    (hl : ENNReal.ofReal κ * (ENNReal.ofReal r) ^ (a+b) ≤ U * V)
    (hu : V ≤ ENNReal.ofReal (W * r^b)) :
    ENNReal.ofReal (κ/W) * (ENNReal.ofReal r) ^ a ≤ U := by
  have hp : 0 < W * r^b := by positivity
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).mp
  refine le_trans (le_of_eq ?_) (hl.trans (mul_le_mul_right hu _))
  rw [← ENNReal.ofReal_pow hr.le,← ENNReal.ofReal_pow hr.le,
    ← ENNReal.ofReal_mul (div_pos hκ hW).le,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hκ.le,pow_add]
  congr 1
  field_simp

variable [I.Boundaryless] [J.Boundaryless]

theorem product_lower (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J X)
    {κ r : ℝ} (nc : SliceNoncollapsed (g.prod h) κ)
    (p : M) (q : X) (hr : 0 < r)
    (hs : ∀ x ∈ riemannianBallOf g p r, ∀ y ∈ riemannianBallOf h q r,
      metricScalarAt g x + metricScalarAt h y ≤ 1 / r^2) :
    ENNReal.ofReal κ * (ENNReal.ofReal r) ^ (Module.finrank ℝ E + Module.finrank ℝ F) ≤
      vol g p r * vol h q r := by
  rw [← Module.finrank_prod]
  refine le_trans (nc.2 (p,q) r hr ?_) (product_ball g h p q r)
  intro z hz
  rw [metricScalarAt_productMetric]
  exact hs _ (lt_of_le_of_lt (riemannianEDistOf_fst_le_prod g h (p,q) z) hz)
    _ (lt_of_le_of_lt (riemannianEDistOf_snd_le_prod g h (p,q) z) hz)

end AncientKRF.Factor
end
