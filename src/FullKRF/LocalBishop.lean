import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.LocalBallRatio

/- Adapted from Geometry/Comparison/Volume/Bishop/LocalBallRatio.lean of
DifferentialGeometry (Apache-2.0). Here the outer closed ball alone is compact.
The construction of the metric instances and the zero curvature specialization
are included to use the compact-ball comparison without completeness. -/
noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.Volume.Bishop
namespace AncientKRF.Paper
set_option maxHeartbeats 800000

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem compact_bishop_cross
    (g : SmoothRiemannianMetric I M)
    (p : M) {q r R : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hrR : r ≤ R)
    (hc : IsCompact (riemannianClosedBallOf g p R))
    (hRic : ∀ y ∈ riemannianBallOf g p R, ∀ v : TangentSpace I y,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * g.inner y v v ≤
        ricciTensor (I := I) g y v v) :
    riemannianVolumeMeasure I M g (riemannianBallOf g p R) *
        ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r) ≤
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g :=
    fun x v => DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hcpt : IsCompact (Metric.closedEBall p (ENNReal.ofReal R)) := by
    have hset : Metric.closedEBall p (ENNReal.ofReal R) =
        {x : M | riemannianEDistOf (I := I) g p x ≤ ENNReal.ofReal R} := by
      ext x
      rw [Metric.mem_closedEBall', IsRiemannianManifold.out (I := I) p x]
      rfl
    rw [hset]
    exact hc
  have hrel := bishop_gromov_of_isCompact_closedEBall g hEnorm p hq hr hrR hcpt
    (fun y v hy => hRic y hy v)
  simpa only [riemannianBallOf, riemannianEDistOf] using hrel

theorem compact_bishop_ratio [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M)
    (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hc : IsCompact (riemannianClosedBallOf g p R))
    (hRic : ∀ y ∈ riemannianBallOf g p R, ∀ v : TangentSpace I y,
      0 ≤ ricciTensor (I := I) g y v v) :
    ENNReal.ofReal ((r / R) ^ Module.finrank ℝ E) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p R) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  set n : ℕ := Module.finrank ℝ E with hndef
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hR : 0 < R := hr.trans_le hrR
  have hrel := compact_bishop_cross g p (q := 0) le_rfl hr hrR hc
    (fun y hy v => by simpa using hRic y hy v)
  have hmodel (s : ℝ) (hs : 0 ≤ s) :
      ENNReal.ofReal (hyperbolicRadialVolume 0 (n - 1) s) =
        ENNReal.ofReal (s ^ n) * ENNReal.ofReal ((n : ℝ)⁻¹) := by
    have hnR : ((n - 1 : ℕ) : ℝ) + 1 = n := by
      rw [Nat.cast_sub hnpos]
      norm_num
    rw [hyperbolicRadialVolume_zero, Nat.sub_add_cancel hnpos, hnR, div_eq_mul_inv,
      ENNReal.ofReal_mul (pow_nonneg hs n)]
  rw [hmodel r hr.le, hmodel R hR.le] at hrel
  have hp : ENNReal.ofReal ((n : ℝ)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hnpos))).ne'
  have hcross : riemannianVolumeMeasure I M g (riemannianBallOf g p R) * ENNReal.ofReal (r ^ n) ≤
      ENNReal.ofReal (R ^ n) * riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
    apply (ENNReal.mul_le_mul_iff_left hp ENNReal.ofReal_ne_top).mp
    calc riemannianVolumeMeasure I M g (riemannianBallOf g p R) * ENNReal.ofReal (r ^ n) *
          ENNReal.ofReal ((n : ℝ)⁻¹)
        = riemannianVolumeMeasure I M g (riemannianBallOf g p R) *
          (ENNReal.ofReal (r ^ n) * ENNReal.ofReal ((n : ℝ)⁻¹)) := by rw [mul_assoc]
      _ ≤ ENNReal.ofReal (R ^ n) * ENNReal.ofReal ((n : ℝ)⁻¹) *
          riemannianVolumeMeasure I M g (riemannianBallOf g p r) := hrel
      _ = ENNReal.ofReal (R ^ n) * riemannianVolumeMeasure I M g (riemannianBallOf g p r) *
          ENNReal.ofReal ((n : ℝ)⁻¹) := by ring
  have hRn0 : ENNReal.ofReal (R ^ n) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hR n)).ne'
  apply (ENNReal.mul_le_mul_iff_right hRn0 ENNReal.ofReal_ne_top).mp
  calc ENNReal.ofReal (R ^ n) * (ENNReal.ofReal ((r / R) ^ n) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p R))
      = riemannianVolumeMeasure I M g (riemannianBallOf g p R) *
        ENNReal.ofReal (R ^ n * (r / R) ^ n) := by
        rw [ENNReal.ofReal_mul (pow_nonneg hR.le n)]
        ring
    _ = riemannianVolumeMeasure I M g (riemannianBallOf g p R) * ENNReal.ofReal (r ^ n) := by
        rw [← mul_pow, mul_div_cancel₀ r hR.ne']
    _ ≤ ENNReal.ofReal (R ^ n) * riemannianVolumeMeasure I M g (riemannianBallOf g p r) := hcross

end AncientKRF.Paper
end
