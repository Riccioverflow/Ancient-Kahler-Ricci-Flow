/-
Adapted from DifferentialGeometry v1.0.0, Geometry/Metric/Convergence/
Noncollapsing.lean and SourceCapture.lean.
Copyright 2026 The DifferentialGeometry contributors. Apache-2.0.
Modified for scalar-controlled balls in arbitrary dimension and for
comparison maps with uniform estimates on compact sets.
See DifferentialGeometry-LICENSE and DifferentialGeometry-NOTICE.
-/
import KRFExperiment.Noncollapse
import DifferentialGeometry.Geometry.Metric.Convergence.SourceCapture
import DifferentialGeometry.Geometry.Metric.Measure.PartialDiffeomorph

/-!
# Preserving the original volume constant

Use a smaller target ball to leave room for scalar curvature error.
Inverse distance control puts the whole ball in the image of the chart.
An upper bound for the Jacobian then gives the desired lower bound for
the volume of the limit ball, after the radius increases to r.
-/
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
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
  {κ : ℝ}

private local instance borelM : MeasurableSpace M := borel M
private local instance isBorelM : BorelSpace M := ⟨rfl⟩
private local instance borelN : MeasurableSpace N := borel N
private local instance isBorelN : BorelSpace N := ⟨rfl⟩

def Close (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (F : PartialDiffeomorph I I M N ∞) (K : Set M) (δ : ℝ) : Prop :=
  K ⊆ F.source ∧ ∀ x ∈ K, metricScalarAt h (F x) ≤ metricScalarAt g x + δ ∧
    ∀ v : TangentSpace I x, |h.inner (F x) (mfderiv I I (F : M → N) x v)
      (mfderiv I I (F : M → N) x v) - g.inner x v v| ≤ δ * g.inner x v v

variable [NeZero (Module.finrank ℝ E)]

theorem buffered (g : SmoothRiemannianMetric I M)
    (hc : RiemannianMetricComplete g) (z : M) {s r ε : ℝ} (hs : 0 < s) (he : 0 < ε)
    (hbuffer : (1+ε)*s < r)
    (hcurv : ∀ x ∈ riemannianBallOf g z r, metricScalarAt g x ≤ 1/r^2)
    (h : SmoothRiemannianMetric I N) (hn : SliceNoncollapsed h κ)
    (F : PartialDiffeomorph I I M N ∞)
    (close : Close g h F (riemannianClosedBallOf g z ((1+ε)*(3*s+2)))
      (min (ε/(1+ε)) (1/s^2 - 1/r^2))) :
    ENNReal.ofReal κ * ENNReal.ofReal s ^ Module.finrank ℝ E ≤
      ENNReal.ofReal (Real.sqrt ((1+ε)^Module.finrank ℝ E)) *
        riemannianVolumeMeasure I M g (riemannianBallOf g z r) := by
  let K := riemannianClosedBallOf g z ((1+ε)*(3*s+2))
  have hr := (mul_pos (by linarith : 0 < 1 + ε) hs).trans hbuffer
  have hquad (x : M) (hx : x ∈ K) (v : TangentSpace I x) :=
    ((close.2 x hx).2 v).trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (DifferentialGeometry.metric_inner_self_nonneg g x v))
  have hcmp (x : M) (hx : x ∈ K) (v : TangentSpace I x) :=
    quadratic_comparison_of_relative_error (metric_inner_self_nonneg g x v)
      (metric_inner_self_nonneg h (F x) _) he (hquad x hx v)
  have hcap := (inverse_distance_control_on_buffered_metric_ball
    g h F z (by linarith : 1 ≤ 1 + ε) hs.le (hc.closedEBall_isCompact z _) close.1
    (fun x hx v => (hcmp x hx v).1) (fun x hx v => (hcmp x hx v).2)).1
  let B := riemannianBallOf h (F z) s
  have inside (y : N) (hy : y ∈ B) :
      y ∈ F.target ∧ F.symm y ∈ K ∧ F.symm y ∈ riemannianBallOf g z r := by
    have hyc : y ∈ riemannianClosedBallOf h (F z) s := by
      change riemannianEDistOf h (F z) y < ENNReal.ofReal s at hy
      exact hy.le
    obtain ⟨hyt,hyz⟩ := hcap y hyc
    exact ⟨hyt,hyz.trans (ENNReal.ofReal_le_ofReal (by nlinarith)),
      hyz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 hbuffer)⟩
  have hlower := hn.2 (F z) s hs (by
    intro y hy
    obtain ⟨hyt,hyk,hyr⟩ := inside y hy
    have hy' := (close.2 _ hyk).1
    rw [show F (F.symm y) = y from F.right_inv' hyt] at hy'
    linarith [hcurv _ hyr, min_le_right (ε/(1+ε)) (1/s^2 - 1/r^2)])
  let A := F.source ∩ (F : M → N) ⁻¹' B
  have hBo : IsOpen B :=
    isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist
      h (F z)) continuous_const
  have hA : MeasurableSet A :=
    (F.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage F.open_source hBo).measurableSet
  have hsub : A ⊆ K ∩ riemannianBallOf g z r := by
    intro x hx
    have ha := (inside (F x) hx.2).2
    rwa [show F.symm (F x) = x from F.left_inv' hx.1] at ha
  have himage : (F : M → N) '' A = B := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx.2
    · intro hy
      have hyt := (inside y hy).1
      exact ⟨F.symm y, ⟨F.map_target' hyt, show F (F.symm y) ∈ B by rwa [show F (F.symm y) = y from F.right_inv' hyt]⟩,
        F.right_inv' hyt⟩
  have hu (x : M) (hx : x ∈ A) (v : TangentSpace I x) :
      h.inner (F x) (mfderiv I I (F : M → N) x v) (mfderiv I I (F : M → N) x v) ≤
        (1+ε)*g.inner x v v := by
    have ht := le_trans (le_abs_self _) (hquad x (hsub hx).1 v)
    have hh := mul_le_mul_of_nonneg_right
      (div_le_self he.le (by linarith : 1 ≤ 1+ε)) (metric_inner_self_nonneg g x v)
    linarith
  have hv := DifferentialGeometry.Geometry.Metric.volume_image_le_of_quadratic_bound g h F hA
    inter_subset_left (by linarith : 0 < 1+ε) hu
  rw [himage] at hv
  exact hlower.trans (hv.trans (mul_le_mul_right (measure_mono (hsub.trans inter_subset_right)) _))


theorem pass (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (h : ℕ → SmoothRiemannianMetric I N) (hn : ∀ i, SliceNoncollapsed (h i) κ)
    (F : ℕ → PartialDiffeomorph I I M N ∞)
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
