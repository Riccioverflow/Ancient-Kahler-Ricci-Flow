import KRFPropagation.Detect
/-! # Passing lower bounds from target balls to the limit -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
namespace AncientKRF.Volume
set_option maxHeartbeats 800000
universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [NeZero (Module.finrank ℝ E)]

/-- The high point is chosen in a ball for the target metric.
The inverse estimate puts a preimage in a larger compact ball.
This uses the same estimate as the proof of Volume.buffered. -/
theorem capture (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (z : M) {s δ : ℝ} (hs : 0 < s)
    (h : SmoothRiemannianMetric I N) (F : PartialDiffeomorph I I M N ∞)
    (close : Close g h F (riemannianClosedBallOf g z ((1+1)*(3*s+2)))
      (min (1/(1+1)) (δ/2)))
    (high : ∃ y ∈ riemannianBallOf h (F z) s, δ ≤ metricScalarAt h y) :
    ∃ x ∈ riemannianClosedBallOf g z (2*s), δ/2 ≤ metricScalarAt g x := by
  let K := riemannianClosedBallOf g z ((1+1)*(3*s+2))
  have hquad (x : M) (hx : x ∈ K) (v : TangentSpace I x) :=
    ((close.2 x hx).2 v).trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (metric_inner_self_nonneg g x v))
  have hcmp (x : M) (hx : x ∈ K) (v : TangentSpace I x) :=
    quadratic_comparison_of_relative_error (metric_inner_self_nonneg g x v)
      (metric_inner_self_nonneg h (F x) _) (show (0:ℝ) < 1 from zero_lt_one) (hquad x hx v)
  have hcap := (inverse_distance_control_on_buffered_metric_ball
    g h F z (by norm_num : (1:ℝ) ≤ 1 + 1) hs.le (hc.closedEBall_isCompact z _) close.1
    (fun x hx v => (hcmp x hx v).1) (fun x hx v => (hcmp x hx v).2)).1
  obtain ⟨y,hy,hh⟩ := high
  change riemannianEDistOf h (F z) y < ENNReal.ofReal s at hy
  have hyc : y ∈ riemannianClosedBallOf h (F z) s := hy.le
  obtain ⟨hyt,hyz⟩ := hcap y hyc
  have hK : F.symm y ∈ K := hyz.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hv := (close.2 _ hK).1
  rw [show F (F.symm y) = y from F.right_inv' hyt] at hv
  refine ⟨F.symm y,hyz.trans (ENNReal.ofReal_le_ofReal (by linarith)),?_⟩
  linarith [min_le_right ((1:ℝ)/(1+1)) (δ/2)]

end AncientKRF.Volume
