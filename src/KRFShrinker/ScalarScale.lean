/-
Adapted from DifferentialGeometry, Estimates/AncientScalarTimeControl.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for H03: expose the dependence of Shi's bound on dimension and
curvature, then apply the same estimate at every backward dilation scale.
-/
import KRFPropagation.Variation
import KRFDilation.Compactness

/-! # Scale-invariant scalar control for retiming the regularized action -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.SolutionBasic
namespace AncientKRF.Reduced
set_option maxHeartbeats 1200000
open Set
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

private local instance scalarTimeControlC2 : IsManifold I 2 M :=
  IsManifold.of_le (n := ∞) (by decide)

def scalarConstant (d : ℕ) (K : ℝ) : ℝ :=
  (d : ℝ)^6 * (shiCompleteGlobalBound d 2 * K * (1 + Real.sqrt K)^2) +
    2 * (d : ℝ)^4 * K^2

private theorem derivative_bound
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b K : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (hK : 0 < K)
    (hcomplete : ∀ t ≤ b, RiemannianMetricComplete (I := I) (S.metric t))
    (hcurv : ∀ t ≤ b, ∀ x : M,
      normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x) ≤ K ^ 2) :
    ∀ t < b, ∀ x : M,
      |deriv (fun s : ℝ => S.scalar s x) t| ≤ scalarConstant (Module.finrank ℝ E) K := by
  let d : ℝ := Module.finrank ℝ E
  let B : ℝ := shiCompleteGlobalBound (Module.finrank ℝ E) 2 * K * (1 + Real.sqrt K) ^ 2
  intro t ht x
  let W := Analysis.TimeInterval.RealTimeInterval.closedOpen (t - 2) b (by linarith : t - 2 < b)
  let S' := S
  have hS' : IsSolutionOn S' W := isSolutionOn_timeRestrict hS
    (by intro s hs; rw [hcarrier]; exact hs.2.le)
    (by intro s hs; rw [hregular]; exact hs.2)
  have hcurv' : ∀ s ∈ Icc (t - 1) t, ∀ y : M,
      nablaKRm04NormSqIntrinsic S' 0 s y ≤ K ^ 2 := by
    intro s hs y
    simpa only [nablaKRm04NormSqIntrinsic, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero, Nat.add_zero,
      S'] using
      hcurv s (hs.2.trans ht.le) y
  have hsecond : Real.sqrt (nablaKRm04NormSqIntrinsic S 2 t x) ≤ B := by
    have h := shi_positive_slab_of_solution S' hS' (a₀ := t - 1) (a := t) (b := t)
      (by linarith) (by linarith) ht hK (hcomplete (t - 1) (by linarith)) hcurv'
      2 t ⟨le_rfl, le_rfl⟩ x
    have hdifference : t - (t - 1) = 1 := by ring
    have hrestrict : nablaKRm04NormSqIntrinsic S' 2 t x =
        nablaKRm04NormSqIntrinsic S 2 t x := rfl
    rw [hrestrict, hdifference, Real.sqrt_one, div_one] at h
    exact h
  have hlap := RicciFlow.Estimates.abs_laplacian_scalar_le_second_curvature S t x
  have hlap' : |DifferentialGeometry.Geometry.Operator.Family.laplacianAt (DifferentialGeometry.Geometry.Metric.Family.flowG S) t (S.scalar t) x| ≤ d ^ 6 * B :=
    hlap.trans (mul_le_mul_of_nonneg_left hsecond (by positivity))
  have hric := DifferentialGeometry.Geometry.Metric.Family.ricTower_normSq_le (I := I) S t 0 x
  have hzero : nablaKRm04NormSqIntrinsic S 0 t x ≤ K ^ 2 := by
    simpa only [nablaKRm04NormSqIntrinsic, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero, Nat.add_zero] using
      hcurv t ht.le x
  have hric' : normSq0S (I := I) (S.metric t) x 2 (S.ricci t x) ≤ d ^ 4 * K ^ 2 :=
    hric.trans (mul_le_mul_of_nonneg_left hzero (by positivity))
  have hric0 : 0 ≤ normSq0S (I := I) (S.metric t) x 2 (S.ricci t x) :=
    normSq0S_nonneg _ _ _ _
  have htreg : t ∈ D.regular := by rwa [hregular]
  have hevol := scalar_curvature_evolution S hS ⟨t, htreg⟩ x
  rw [(hevol.hasDerivAt (D.regular_mem_nhds htreg)).deriv]
  change _ ≤ d ^ 6 * B + 2 * d ^ 4 * K ^ 2
  calc
    |DifferentialGeometry.Geometry.Operator.Family.laplacianAt (DifferentialGeometry.Geometry.Metric.Family.flowG S) t (S.scalar t) x +
        2 * normSq0S (I := I) (S.metric t) x 2 (S.ricci t x)|
        ≤ |DifferentialGeometry.Geometry.Operator.Family.laplacianAt (DifferentialGeometry.Geometry.Metric.Family.flowG S) t (S.scalar t) x| +
          |2 * normSq0S (I := I) (S.metric t) x 2 (S.ricci t x)| := abs_add_le _ _
    _ ≤ d ^ 6 * B + 2 * d ^ 4 * K ^ 2 := by
      rw [abs_of_nonneg (by linarith :
        0 ≤ 2 * normSq0S (I := I) (S.metric t) x 2 (S.ricci t x))]
      linarith

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem scalar_sub_le_of_derivative_bound
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b C s t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (hbound : ∀ r < b, ∀ x : M, |deriv (fun u : ℝ => S.scalar u x) r| ≤ C)
    (hst : s ≤ t) (ht : t ≤ b) (x : M) :
    |S.scalar t x - S.scalar s x| ≤ C * (t - s) := by
  have hmap : Continuous (fun r : ℝ => (r, x)) := continuous_id.prodMk continuous_const
  have hmaps : MapsTo (fun r : ℝ => (r, x)) (Icc s t) (D.carrier ×ˢ (univ : Set M)) :=
    fun r hr => ⟨by rw [hcarrier]; exact hr.2.trans ht, mem_univ x⟩
  have hcont := hS.scalarCont.comp hmap.continuousOn hmaps
  have hderiv (r : ℝ) (hr : r ∈ Ico s t) :
      HasDerivWithinAt (fun u : ℝ => S.scalar u x)
        (deriv (fun u : ℝ => S.scalar u x) r) (Ici r) r := by
    have hrreg : r ∈ D.regular := by rw [hregular]; exact hr.2.trans_le ht
    have hdiff : DifferentiableAt ℝ (fun u : ℝ => S.scalar u x) r :=
      (hS.scalarTime (K := D.carrier) (D.regular_subset hrreg) (fun _ h => h) x).differentiableAt
        (D.regular_mem_nhds hrreg)
    exact hdiff.hasDerivAt.hasDerivWithinAt
  have hnorm : ∀ r ∈ Ico s t, ‖deriv (fun u : ℝ => S.scalar u x) r‖ ≤ C :=
    fun r hr => hbound r (hr.2.trans_le ht) x
  exact norm_image_sub_le_of_norm_deriv_right_le_segment hcont hderiv hnorm
    t ⟨hst, le_rfl⟩

variable {F : AncientFlow I M}

omit [NeZero (Module.finrank ℝ E)] in
private theorem dilate_on_past {r : ℝ} (hr : 0 < r) :
    IsSolutionOn (F.dilate hr) (RealTimeInterval.infiniteClosed 0 0 le_rfl) := by
  have hp (u : ℝ) (hu : u ≤ 0) : -r + u/r⁻¹ < 0 := by
    rw [div_inv_eq_mul]
    linarith [mul_nonpos_of_nonpos_of_nonneg hu hr.le]
  apply isSolutionOn_of_joint_metric (RealTimeInterval.infiniteClosed 0 0 le_rfl)
    (uniqueDiffOn_Iic 0) (F.dilate hr).metric
    (F.zoom_smooth (-r) (inv_pos.mpr hr) _ (fun u hu => (hp u hu).le))
  intro u hu x v w
  rw [← metricRicciAt_apply_eq_ricciTensor]
  exact (F.zoom_equation (-r) (inv_pos.mpr hr) (hp u (le_of_lt (show u < 0 from hu))) x v w).hasDerivWithinAt

/-- The error term is independent of the point, time and dilation factor. -/
theorem scalar_retime (hi : F.IsTypeI) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ c : ℝ, 1 ≤ c → ∀ s : ℝ, ∀ x : M,
      s^2 * F.S.scalar (-(s^2)) x ≤
        s^2 * F.S.scalar (-((c*s)^2)) x + D * (c^2-1) := by
  obtain ⟨K,hK,hbound⟩ := AncientFlow.dilate_typeI hi
  have hD : 0 ≤ scalarConstant (Module.finrank ℝ E) K := by
    unfold scalarConstant
    have h0 := shiCompleteGlobalBound_nonneg (Module.finrank ℝ E) 2
    positivity
  refine ⟨_,hD,fun c hc s x => ?_⟩
  have hc' : 1 ≤ c^2 := by nlinarith
  by_cases hs : s = 0
  · simpa only [hs, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] using
      mul_nonneg hD (sub_nonneg.mpr hc')
  have hr := sq_pos_of_ne_zero hs
  have hsol := dilate_on_past (F := F) hr
  have hcomplete (u : ℝ) (hu : u ≤ 0) :
      RiemannianMetricComplete ((F.dilate hr).metric u) := by
    rw [F.dilate_metric]
    exact (F.complete _ (mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith))).scaleMetric _ _
  have hcurv (u : ℝ) (hu : u ≤ 0) (y : M) :
      normSq0S ((F.dilate hr).metric u) y 4 ((F.dilate hr).rm04 u y) ≤ K^2 := by
    have h0 := (hbound _ hr u (by linarith) y).trans
      (div_le_self hK.le (show 1 ≤ 1-u by linarith))
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h0 2
    rw [Real.sq_sqrt (normSq0S_nonneg _ _ _ _)] at h1
    exact h1
  have hder := derivative_bound _ hsol (b := 0) rfl rfl hK hcomplete hcurv
  have ht := scalar_sub_le_of_derivative_bound _ hsol (b := 0) rfl rfl hder
    (s := 1-c^2) (by linarith : 1-c^2 ≤ 0) le_rfl x
  rw [F.dilate_scalar,F.dilate_scalar, show s^2*(0-1) = -(s^2) by ring,
    show s^2*(1-c^2-1) = -((c*s)^2) by ring, show (0:ℝ)-(1-c^2) = c^2-1 by ring] at ht
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans ht)

end AncientKRF.Reduced
end
