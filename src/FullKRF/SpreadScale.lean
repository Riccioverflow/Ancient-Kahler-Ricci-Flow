import FullKRF.RealDetect

/-! # An expanding radius with compensation for distance distortion -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M}

namespace ScalarSpread
open RealPropagation
open Propagation
open Harnack hiding clock penalty
open Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 1100000
variable [SigmaCompactSpace M] {F : AncientFlow I M} {K a b L B T : ℝ}

variable {q w P Z A c : ℝ} {N : ℕ}

/-- The squared length grows linearly from a positive starting scale. -/
def span (a q t : ℝ) := q + (t-a)
def width (a q t : ℝ) := Real.sqrt (span a q t)
def drift (P a t : ℝ) := 2*P*(clock a - clock t)
def unit (P a q t : ℝ) := ((2*P+1)*width a q t)⁻¹
def level (P a q : ℝ) (d : ℝ → M → ℝ) (t : ℝ) (x : M) :=
  unit P a q t * (drift P a t + d t x)
def weight (N : ℕ) (a q c t : ℝ) := c / (span a q t)^N

theorem span_pos (hq : 0 < q) (ha : a ≤ t) : 0 < span a q t :=
  add_pos_of_pos_of_nonneg hq (sub_nonneg.mpr ha)

theorem width_pos (hq : 0 < q) (ha : a ≤ t) : 0 < width a q t :=
  Real.sqrt_pos.mpr (span_pos hq ha)

theorem width_sq (hq : 0 < q) (ha : a ≤ t) : width a q t ^ 2 = span a q t :=
  Real.sq_sqrt (span_pos hq ha).le

theorem width_mono (a q : ℝ) : Monotone (width a q) :=
  fun _ _ h => Real.sqrt_le_sqrt (add_le_add le_rfl (by linarith))

theorem unit_pos (hp : 0 ≤ P) (hq : 0 < q) (ha : a ≤ t) : 0 < unit P a q t :=
  inv_pos.mpr (mul_pos (by positivity) (width_pos hq ha))

theorem drift_le (hp : 0 ≤ P) (hq : 0 < q) (ha : a ≤ t) (ht : t ≤ 0) :
    drift P a t ≤ 2*P*width a q t := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hm := clock_anti ha
  have hn := mul_nonneg (clock_pos ht).le (sub_nonneg.mpr hm)
  have hh := width_sq hq ha
  unfold span at hh
  nlinarith [clock_sq ht,clock_sq (ha.trans ht),width_pos hq ha]

omit [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] in
theorem outer {d : ℝ → M → ℝ} (hp : 0 ≤ P) (hq : 0 < q) (ha : a ≤ t) (ht : t ≤ 0)
    (hd : 1 ≤ level P a q d t x) : width a q t ≤ d t x := by
  have hw := width_pos hq ha
  rw [level,unit,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hd
  linarith [drift_le hp hq ha ht]

theorem drift_deriv (P a : ℝ) (ht : t ≤ 0) :
    HasDerivAt (drift P a) (P / clock t) t := by
  have h := ((hasDerivAt_id' t).const_sub (1:ℝ)).sqrt (by linarith)
  convert (h.const_sub (clock a)).const_mul (2*P) using 1
  · rfl
  unfold clock
  ring

theorem span_deriv (a q t : ℝ) : HasDerivAt (span a q) 1 t :=
  ((hasDerivAt_id' t).sub_const a).const_add q

theorem unit_deriv (hp : 0 ≤ P) (hq : 0 < q) (ha : a ≤ t) :
    HasDerivAt (unit P a q) (-(unit P a q t)/(2*span a q t)) t := by
  have hv := span_pos hq ha
  have hl := width_pos hq ha
  have hd : HasDerivAt (width a q) (1/(2*width a q t)) t :=
    (span_deriv a q t).sqrt hv.ne'
  convert (hd.const_mul (2*P+1)).inv (by dsimp; positivity) using 1
  · rfl
  simp only [unit]
  rw [← width_sq hq ha]
  field_simp

theorem weight_deriv (N : ℕ) (c : ℝ) (hq : 0 < q) (ha : a ≤ t) :
    HasDerivAt (weight N a q c) (-N * weight N a q c t / span a q t) t := by
  have hv := span_pos hq ha
  convert (hasDerivAt_const t c).div ((span_deriv a q t).pow N) (by simp only [Pi.pow_apply]; positivity) using 1
  · rfl
  simp only [weight,Pi.pow_apply]
  cases N with
  | zero => simp
  | succ N =>
    rw [Nat.add_sub_cancel,pow_succ]
    field_simp
    ring

end ScalarSpread
end AncientKRF
end
