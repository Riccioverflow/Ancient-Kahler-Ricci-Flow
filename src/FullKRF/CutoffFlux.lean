import FullKRF.CutoffPair

/-! # Weighted Green identity with an error depending only on the gradient of the cutoff -/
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
variable (g : SmoothRiemannianMetric I M) (χ : C^∞⟮I, M; ℝ⟯)


local notation "vol" g:arg => riemannianVolumeMeasure (I := I) (M := M) g

def crossTerm (Y : CovField I M j) (V : CovField I M (j+1)) (x : M) : ℝ :=
  χ x * inner0S g x (j+1)
    ((Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) 0 j x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => Y y) x)))
        (TensorRS.unitZeroSec (I := I) (M := M) x)) (V x)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
theorem cross_le (Y : CovField I M j) (V : CovField I M (j+1)) (x : M) :
    2 * |crossTerm g χ Y V x| ≤ χ x ^ 2 * sq g Y x + slope g χ x * sq g V x := by
  have hc := inner0S_sq_le_mul g x (j+1)
    ((Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) 0 j x
      ((mvfderiv (I := I) (χ : M → ℝ) x).smulRight
        (unitScalarRSLiftSection (I := I) (M := M) (fun y => Y y) x)))
        (TensorRS.unitZeroSec (I := I) (M := M) x)) (V x)
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.normSq0S_covGradBundleEquiv_smulRight,unitScalarRSLiftSection_apply_unit] at hc
  have hh : crossTerm g χ Y V x ^ 2 ≤
      (χ x ^ 2 * sq g Y x) * (slope g χ x * sq g V x) := by
    rw [crossTerm,mul_pow]
    exact (mul_le_mul_of_nonneg_left hc (sq_nonneg (χ x))).trans_eq
      (by unfold sq slope; ring)
  have ha := mul_nonneg (sq_nonneg (χ x)) (sq_pos g Y x)
  have hb := mul_nonneg (slope_pos g χ x) (sq_pos g V x)
  nlinarith only [hh,sq_abs (crossTerm g χ Y V x),abs_nonneg (crossTerm g χ Y V x),
    add_nonneg ha hb,sq_nonneg (χ x ^ 2 * sq g Y x - slope g χ x * sq g V x)]

theorem weighted_green (hχ : HasCompactSupport (χ : M → ℝ))
    (Y : CovField I M j) (V : CovField I M (j+1))
    {e : M → ℝ} (hi : Integrable e (vol g)) (he : ∀ x, slope g χ x * sq g V x ≤ e x) :
    |integral g χ (pair g (covDiv0SField g V) Y) +
      integral g χ (pair g (metricNabla0S g Y) V)| ≤
      integral g χ (sq g Y) + ∫ x, e x ∂(vol g) := by
  have h := integral_sq_weighted_covDiv0SField_eq_neg_metricNabla0S_of_hasCompactSupport
    g j χ hχ Y V
  have heq : integral g χ (pair g (covDiv0SField g V) Y) =
      -integral g χ (pair g (metricNabla0S g Y) V) -
      2 * ∫ x, crossTerm g χ Y V x ∂(vol g) := h
  rw [heq,show ∀ a b : ℝ, -a-b+a = -b from fun _ _ => by ring,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hy := integrable g χ hχ (sq_cont g Y)
  unfold integral
  rw [← MeasureTheory.integral_add hy hi]
  by_cases hc : Integrable (crossTerm g χ Y V) (vol g)
  · refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) zero_le_two).trans ?_
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_mono (hc.abs.const_mul 2) (hy.add hi)
    exact fun x => (cross_le g χ Y V x).trans (add_le_add le_rfl (he x))
  rw [integral_undef hc,abs_zero,mul_zero]
  exact integral_nonneg fun x => add_nonneg (mul_nonneg (sq_nonneg _) (sq_pos g Y _))
    ((mul_nonneg (slope_pos g χ x) (sq_pos g V x)).trans (he x))

end Frequency

end Paper
end AncientKRF
end
