import FullKRF.RealCost

/-! # Distance and quadratic reduced-length bounds on the rescaled slices
Adapted from H03 KRFPropagation.{ClockDistance,Scaled}.
-/

noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.RealReduced
open AncientKRF.Reduced
set_option maxHeartbeats 1700000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {κ b K a d T : ℝ} {γ : ℝ → M}


open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Metric
open Harnack.Height

variable [ConnectedSpace M]

/-- The origin 1 in the reflected time is fixed by the decay cap.
At an interior time s the denominator of the cap is exactly s. -/
theorem radius_dini (h : RealControl F) (k : Propagation.Cap F K)
    (hk : 0 < K) (hdim : 2 ≤ Module.finrank ℝ E)
    (p y : M) {s : ℝ} (hs : 1 < s) :
    UpperRightDiniLE (fun t => radius F.S p (1-t) y) s
      (2*((Module.finrank ℝ E : ℝ)+1)*K/Real.sqrt s) := by
  have hs' := zero_lt_one.trans hs
  have ht : 1-s < 0 := sub_neg.mpr hs
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hd := upperRightDiniLE_moving_distance_of_endpoint_ricci_bounds_of_two_le_finrank
    F.S F.onPast hdim (T := 1) hs' hk ht (F.complete _ ht.le)
    (fun _ : ℝ => p) (fun _ : ℝ => y) contMDiffAt_const contMDiffAt_const
    (vx := 0) (vy := 0) (by simp [mfderiv_const]) (by simp [mfderiv_const]) (by
      intro z w _
      have hr := (h.nonneg _ ht.le z).diag w
      have hw : ricciTensor (F.S.metric (1-s)) z w w ≤
          F.S.scalar (1-s) z * (F.S.metric (1-s)).inner z w w := by
        exact hr
      have hc := k _ ht.le z
      rw [Propagation.clock_sq ht.le,show 1-(1-s) = s by ring] at hc
      have hk' : K^2/s ≤ 3*K^2/s := by
        exact div_le_div_of_nonneg_right (by linarith [sq_nonneg K]) hs'.le
      exact hw.trans (mul_le_mul_of_nonneg_right (hc.trans hk') (metric_inner_self_nonneg _ _ _)))
  rw [add_zero,add_zero] at hd
  exact hd

theorem radius_growth (h : RealControl F) (k : Propagation.Cap F K)
    (hk : 0 < K) (hdim : 2 ≤ Module.finrank ℝ E) (hb : b ≤ 0) (ht : 0 < T)
    (p y : M) :
    radius F.S p (b-T) y ≤ radius F.S p b y +
      distortion (Module.finrank ℝ E) K*(Real.sqrt (1-b+T) - Real.sqrt (1-b)) := by
  have hu : 0 < 1-b := by linarith
  have hv : 1-b < 1-b+T := lt_add_of_pos_right _ ht
  let g := fun s : ℝ => radius F.S p (1-s) y
  have hc : ContinuousOn g (Icc (1-b) (1-b+T)) := by
    refine (radius_continuous F p y hb (b-T)).comp
      (f := fun s : ℝ => 1-s) (continuous_const.sub continuous_id).continuousOn ?_
    intro s hs
    exact ⟨by linarith only [hs.2],by linarith only [hs.1]⟩
  have hi := integrate_inverse_root hu hv hc
    (c := 2*((Module.finrank ℝ E : ℝ)+1)*K)
    (fun s hs => radius_dini h k hk hdim p y (by linarith only [hs.1,hb] : 1 < s))
  simp only [g,show 1-(1-b+T) = b-T by ring,show 1-(1-b) = b by ring] at hi
  exact hi

theorem additive_growth (h : RealControl F) (k : Propagation.Cap F K)
    (hk : 0 < K) (hdim : 2 ≤ Module.finrank ℝ E) (hb : b ≤ 0) (ht : 0 < T)
    (p y : M) :
    radius F.S p (b-T) y ≤ radius F.S p b y +
      distortion (Module.finrank ℝ E) K*Real.sqrt T := by
  have hu : 0 ≤ 1-b := by linarith
  have hv : Real.sqrt (1-b+T) ≤ Real.sqrt (1-b) + Real.sqrt T := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [add_sq,Real.sq_sqrt hu,Real.sq_sqrt ht.le]
    linarith only [show 0 ≤ 2*Real.sqrt (1-b)*Real.sqrt T by positivity]
  exact (radius_growth h k hk hdim hb ht p y).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hv])
      (distortion_pos _ hk).le))

end AncientKRF.RealReduced
end

noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.RealReduced
open AncientKRF.Reduced
set_option maxHeartbeats 1700000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {κ b K a d T : ℝ} {γ : ℝ → M}

open Harnack.Height
open DifferentialGeometry.Geometry.Comparison.BonnetMyers

omit [BoundarylessManifold I M] in
theorem slice_ricci [NeZero (Module.finrank ℝ E)] (h : RealControl F) (hb : b ≤ 0) (ht : 0 < T) :
    RicciBoundedBelow (I := I) (slice F b ht) 0 := by
  intro x v
  have hs := (sub_le_self b ht.le).trans hb
  rw [zero_mul,Reduced.slice,ricciTensor_scaleMetric,← metricRicciAt_apply_eq_ricciTensor]
  exact h.nonneg _ hs x v

variable [ConnectedSpace M]

theorem normalized_upper (h : RealControl F) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (ht : 0 < T) (p y : M) :
    redLength F.S b p y T ≤ K^2 + (riemannianEDistOf (slice F b ht) p y).toReal^2/4 := by
  rw [slice_radius,div_pow,Real.sq_sqrt ht.le,← div_mul_eq_div_div_swap]
  exact endpoint_upper h k hb ht p y

/-- We retain the leading coefficient 1/4 outside a ball of radius D.
There is no loss of that coefficient in the passage to the remote metric. -/
theorem normalized_lower (h : RealControl F) (k : Propagation.Cap F K)
    (hk : 0 < K) (hdim : 2 ≤ Module.finrank ℝ E) (hb : b ≤ 0) (ht : 0 < T) (p y : M) :
    (max 0 ((riemannianEDistOf (slice F b ht) p y).toReal -
      distortion (Module.finrank ℝ E) K))^2/4 ≤ redLength F.S b p y T := by
  have hs := Real.sqrt_pos.mpr ht
  have nn : 0 ≤ radius F.S p b y := ENNReal.toReal_nonneg
  have hc := additive_growth h k hk hdim hb ht p y
  have he : max 0 ((riemannianEDistOf (slice F b ht) p y).toReal -
      distortion (Module.finrank ℝ E) K) ≤ radius F.S p b y / Real.sqrt T := by
    rw [slice_radius]
    refine max_le (div_nonneg nn hs.le) ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne']
    exact hc
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (le_max_left _ _) he 2) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [div_pow,Real.sq_sqrt ht.le,← div_mul_eq_div_div_swap]
  exact distance_lower h hb ht p y

theorem quadratic_lower (h : RealControl F) (k : Propagation.Cap F K)
    (hk : 0 < K) (hdim : 2 ≤ Module.finrank ℝ E) (hb : b ≤ 0) (ht : 0 < T) (p y : M) :
    (1/8:ℝ)*(riemannianEDistOf (slice F b ht) p y).toReal^2 -
      (distortion (Module.finrank ℝ E) K)^2/4 ≤ redLength F.S b p y T := by
  let D := distortion (Module.finrank ℝ E) K
  let r := (riemannianEDistOf (slice F b ht) p y).toReal
  have hn : 0 ≤ r := ENNReal.toReal_nonneg
  have hd : 0 ≤ D := (distortion_pos _ hk).le
  have he : r ≤ max 0 (r-D) + D := sub_le_iff_le_add.mp (le_max_right _ _)
  have he' := pow_le_pow_left₀ hn he 2
  refine le_trans ?_ (normalized_lower h k hk hdim hb ht p y)
  change 1/8*r^2 - D^2/4 ≤ (max 0 (r-D))^2/4
  linarith only [he',sq_nonneg (max 0 (r-D) - D)]

end AncientKRF.RealReduced
end
