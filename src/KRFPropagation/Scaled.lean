import KRFPropagation.ClockDistance
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBound

/-! # The reduced potential on the rescaled remote slice -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.Reduced
set_option maxHeartbeats 900000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ b K a d T : ℝ} {γ : ℝ → M}

open Harnack.Height
open DifferentialGeometry.Geometry.Comparison.BonnetMyers

/-- The same metric that occurs in the normalized mass formula. -/
def slice (F : AncientFlow I M) (b : ℝ) {T : ℝ} (ht : 0 < T) :=
  scaleMetric T⁻¹ (inv_pos.mpr ht) (F.S.metric (b-T))

omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem slice_complete (F : AncientFlow I M) (hb : b ≤ 0) (ht : 0 < T) :
    RiemannianMetricComplete (I := I) (slice F b ht) :=
  RiemannianMetricComplete.scaleMetric
    (F.complete _ ((sub_le_self _ ht.le).trans hb)) _ (inv_pos.mpr ht)

theorem slice_ricci [NeZero (Module.finrank ℝ E)] (h : F.KappaSolution J κ) (hb : b ≤ 0) (ht : 0 < T) :
    RicciBoundedBelow (I := I) (slice F b ht) 0 := by
  intro x v
  have hs := (sub_le_self b ht.le).trans hb
  rw [zero_mul,slice,ricciTensor_scaleMetric,← metricRicciAt_apply_eq_ricciTensor]
  exact ricci_nonneg (h.kahler _ hs) x (h.bk _ hs x) v

omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem slice_radius (F : AncientFlow I M) (b : ℝ) (ht : 0 < T) (p y : M) :
    (riemannianEDistOf (slice F b ht) p y).toReal =
      radius F.S p (b-T) y / Real.sqrt T := by
  unfold radius
  rw [slice,edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sqrt_inv,div_eq_mul_inv,mul_comm]

omit [BoundarylessManifold I M] in
theorem nonsmall {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0) :
    2 ≤ Module.finrank ℝ E := by
  by_contra h
  exact hx (metricRm04At_eq_zero_of_finrank_le_one _ (by omega) x)

variable [ConnectedSpace M]

theorem normalized_upper (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (ht : 0 < T) (p y : M) :
    redLength F.S b p y T ≤ K^2 + (riemannianEDistOf (slice F b ht) p y).toReal^2/4 := by
  rw [slice_radius,div_pow,Real.sq_sqrt ht.le,← div_mul_eq_div_div_swap]
  exact endpoint_upper h k hb ht p y

/-- We retain the leading coefficient 1/4 outside a ball of radius D.
There is no loss of that coefficient in the passage to the remote metric. -/
theorem normalized_lower (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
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

theorem quadratic_lower (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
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

end AncientKRF.Reduced
