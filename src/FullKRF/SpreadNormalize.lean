import FullKRF.SpreadScale
import FullKRF.SpreadDistance

/-! # Heat and gradient bounds for the dimensionless distance -/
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

private theorem cancel_drift (hp : 0 ≤ P) (hq : 0 < q) (ha : a ≤ t) (ht : t ≤ 0)
    (hl : -(P / min (width a q t) (clock t)) ≤ r) :
    -P / span a q t ≤ unit P a q t * (P/clock t + r) := by
  have hw := width_pos hq ha
  have hc := clock_pos ht
  have h : -(P/width a q t) ≤ P/clock t + r := by
    rcases le_total (width a q t) (clock t) with h|h
    · rw [min_eq_left h] at hl
      linarith [div_nonneg hp hc.le]
    · rw [min_eq_right h] at hl
      linarith [div_nonneg hp hw.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (unit_pos hp hq ha).le)
  rw [← width_sq hq ha,unit]
  field_simp
  nlinarith

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem level_jet {d : ℝ → M → ℝ} (hp : 0 ≤ P) (hq : 0 < q) (ha : a ≤ t) (ht : t ≤ 0)
    (h : Raw F.S d 1 (P / min (width a q t) (clock t)) t x f)
    (hs : slopeSq (F.S.metric t) (f t) x = 1) (hz : level P a q f t x ≤ 2) :
    ∃ R, ScalarJet F.S t x (level P a q f) R ∧ -(P+1)/span a q t ≤ R ∧
      slopeSq (F.S.metric t) (level P a q f t) x = 1 / ((2*P+1)^2 * span a q t) := by
  obtain ⟨j,k⟩ := shift h.jet (drift_deriv P a ht)
  refine ⟨_,j.weight _ (unit_deriv hp hq ha),?_,?_⟩
  · have hw := span_pos hq ha
    have he := cancel_drift hp hq ha ht h.lower
    have hm := div_le_div_of_nonneg_right hz (show 0 ≤ 2*span a q t by positivity)
    rw [show (2:ℝ) / (2*span a q t) = 1/span a q t by field_simp] at hm
    rw [show -(P+1)/span a q t = -(1/span a q t) + -P/span a q t by ring]
    apply add_le_add _ he
    rw [show -unit P a q t / (2*span a q t) * (drift P a t + f t x) =
        -(level P a q f t x / (2*span a q t)) by unfold level; ring]
    exact neg_le_neg hm
  · change slopeSq _ (fun y => unit P a q t * (drift P a t + f t y)) _ = _
    rw [slope_scale j.reg,k,hs,mul_one,unit,inv_pow,mul_pow,width_sq hq ha,one_div]

end ScalarSpread
end AncientKRF
end
