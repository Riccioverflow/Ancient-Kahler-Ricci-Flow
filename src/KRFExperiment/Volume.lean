import KRFExperiment.Window
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Volume consequences of the revised Definition 2.1(ii) -/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {κ A η : ℝ}

theorem SliceNoncollapsed.volume (h : SliceNoncollapsed g κ)
    (p : M) {r : ℝ} (hr : 0 < r)
    (test : ∀ y ∈ riemannianBallOf g p r, metricScalarAt g y ≤ 1 / r^2) :
    ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  rw [ENNReal.ofReal_mul h.1.le, ENNReal.ofReal_pow hr.le]
  exact h.2 p r hr test

theorem NormalizedWindow.volume {S : SolutionFamily (I := I) (M := M)}
    {J : TangentJ I M} {p : M} (w : NormalizedWindow S J p κ A η)
    (he : η ≤ 1) {s : ℝ} (hs : |s| ≤ A) (x : M) :
    ENNReal.ofReal (κ * (1/2 : ℝ) ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M (S.metric s) (riemannianBallOf (S.metric s) x (1/2)) := by
  apply (w.nc s hs).volume x (by norm_num)
  intro y _
  exact (w.scalar s hs y).2.trans (by linarith)

/-- The opening compact-case argument of Theorem 3.3. It suffices to use
the total volume and the scalar test, without controlling the diameter. -/
theorem SliceNoncollapsed.exists_positive [CompactSpace M] [Nonempty M]
    (h : SliceNoncollapsed g κ) (hn : 0 < Module.finrank ℝ E) :
    ∃ p : M, 0 < metricScalarAt g p := by
  by_contra! hnpos
  obtain ⟨x⟩ := ‹Nonempty M›
  let V := riemannianVolumeMeasure I M g Set.univ
  have hf : V ≠ ⊤ :=
    (riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g).measure_univ_lt_top.ne
  let r := max 1 (V.toReal / κ) + 1
  have h1 : 1 ≤ r := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hr : 0 < r := zero_lt_one.trans_le h1
  have hv : V.toReal < κ * r ^ Module.finrank ℝ E := by
    rw [mul_comm, ← div_lt_iff₀ h.1]
    apply lt_of_lt_of_le _ (le_self_pow₀ h1 hn.ne')
    exact (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hvol : ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤ V :=
    (h.volume x hr (fun y _ => (hnpos y).trans (by positivity))).trans
      (measure_mono (Set.subset_univ _))
  exact (not_le.mpr hv) ((ENNReal.ofReal_le_iff_le_toReal hf).mp hvol)

end AncientKRF
end
