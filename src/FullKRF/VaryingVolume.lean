import KRFEternal.Volume

/-
Adapted from DifferentialGeometry v1.0.0, Geometry/Metric/Convergence/
Noncollapsing.lean and SourceCapture.lean.
Copyright 2026 The DifferentialGeometry contributors. Apache-2.0.
Further adapted from KRFEternal.Volume.pass for targets depending on the index.
See DifferentialGeometry-LICENSE and DifferentialGeometry-NOTICE.
-/

/-! # Preservation of the same noncollapse constant for varying target manifolds -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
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
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  {κ : ℝ}

private local instance borelLimit : MeasurableSpace M := borel M
private local instance borelSpaceLimit : BorelSpace M := ⟨rfl⟩

variable [NeZero (Module.finrank ℝ E)]
    {N : ℕ → Type u} [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)] [∀ i, SigmaCompactSpace (N i)]

theorem pass_sequence (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (h : ∀ i, SmoothRiemannianMetric I (N i)) (hn : ∀ i, SliceNoncollapsed (h i) κ)
    (F : ∀ i, PartialDiffeomorph I I M (N i) ∞)
    (control : ∀ K : Set M, IsCompact K → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ i in atTop, Close g (h i) (F i) K δ) :
    SliceNoncollapsed g κ := by
  refine ⟨(hn 0).1,?_⟩
  intro z r hr hcurvature
  let epsilon : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  let s : ℕ → ℝ := fun j => r / (1 + epsilon j) ^ 2
  have hepsilon : Filter.Tendsto epsilon Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hone : Filter.Tendsto (fun j => 1 + epsilon j) Filter.atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (𝓝 1)).add hepsilon
  have hs : Filter.Tendsto s Filter.atTop (𝓝 r) := by
    simpa only [s, Pi.div_def, one_pow, div_one] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => r) Filter.atTop (𝓝 r)).div
        (hone.pow 2) (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
  have hreal : Filter.Tendsto (fun j => ENNReal.ofReal (s j)) Filter.atTop
      (𝓝 (ENNReal.ofReal r)) := by
    simpa only [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hs
  have hleft := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal κ)
    (ENNReal.Tendsto.pow (n := Module.finrank ℝ E) hreal)
    (Or.inr ENNReal.ofReal_ne_top)
  have hsqrt : Filter.Tendsto
      (fun j => Real.sqrt ((1 + epsilon j) ^ Module.finrank ℝ E))
      Filter.atTop (𝓝 (1 : ℝ)) := by
    simpa only [one_pow, Real.sqrt_one, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (hone.pow (Module.finrank ℝ E))
  have hcoef : Filter.Tendsto (fun j => ENNReal.ofReal
      (Real.sqrt ((1 + epsilon j) ^ Module.finrank ℝ E)))
      Filter.atTop (𝓝 (1 : ℝ≥0∞)) := by
    simpa only [_root_.ENNReal.ofReal_one, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsqrt
  have hright : Filter.Tendsto (fun j =>
      ENNReal.ofReal (Real.sqrt ((1 + epsilon j) ^ Module.finrank ℝ E)) *
        riemannianVolumeMeasure I M g (riemannianBallOf g z r))
      Filter.atTop
      (𝓝 (riemannianVolumeMeasure I M g (riemannianBallOf g z r))) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const hcoef (Or.inl one_ne_zero)
  refine le_of_tendsto_of_tendsto' hleft hright fun j => ?_
  have he : 0 < epsilon j := by dsimp only [epsilon]; positivity
  have h1 : 0 < 1 + epsilon j := by linarith
  have hsj : 0 < s j := div_pos hr (sq_pos_of_pos h1)
  have hbuffer : (1 + epsilon j) * s j < r := by
    calc
      (1 + epsilon j) * s j = r / (1 + epsilon j) := by
        dsimp only [s]
        field_simp [ne_of_gt h1]
      _ < r := (div_lt_self hr (by linarith))
  have hsr : s j < r := by nlinarith
  have hδ : 0 < min (epsilon j / (1+epsilon j)) (1/(s j)^2 - 1/r^2) :=
    lt_min (div_pos he h1) (sub_pos.mpr
      (one_div_lt_one_div_of_lt (sq_pos_of_pos hsj) ((sq_lt_sq₀ hsj.le hr.le).2 hsr)))
  obtain ⟨i,hi⟩ := (control _ (hc.closedEBall_isCompact z ((1+epsilon j)*(3*s j+2))) _ hδ).exists
  exact buffered g hc z hsj he hbuffer hcurvature (h i) (hn i) (F i) hi

end AncientKRF.Volume
