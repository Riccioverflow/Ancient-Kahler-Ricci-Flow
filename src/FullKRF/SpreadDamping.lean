import FullKRF.RealDetect

/-! # An integrating factor with bounded total loss on a parabolic interval -/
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

def gain (m : ℕ) (A r s : ℝ) := (A*(1-s)/r^2) ^ ((m:ℝ)⁻¹)
def damping (m : ℕ) (A r s : ℝ) := Real.exp (-2*(m:ℝ)*gain m A r s)
def loss (m : ℕ) (A : ℝ) := Real.exp (2*(m:ℝ)*(2*A)^((m:ℝ)⁻¹))

variable {m : ℕ} {R : ℝ}

theorem gain_bound (hm : 0 < m) (ht : t ≤ 0) (hR : 0 ≤ R)
    (h : ((1-t)*R)^m ≤ A*(1-t)/r^2) : R ≤ gain m A r t / (1-t) := by
  have hv : 0 < 1-t := by linarith
  rw [le_div_iff₀ hv,mul_comm,gain]
  have hh := Real.rpow_le_rpow (pow_nonneg (mul_nonneg hv.le hR) m) h
    (show 0 ≤ (m:ℝ)⁻¹ by positivity)
  rwa [Real.pow_rpow_inv_natCast (mul_nonneg hv.le hR) hm.ne'] at hh

theorem damping_deriv (hm : 0 < m) (hA : 0 < A) (hr : 0 < r) (ht : t ≤ 0) :
    HasDerivAt (damping m A r) (2 * (gain m A r t / (1-t)) * damping m A r t) t := by
  have hv : 0 < 1-t := by linarith
  have hu : 0 < A*(1-t)/r^2 := by positivity
  have h := ((((hasDerivAt_id' t).const_sub 1).const_mul A).div_const (r^2)).rpow_const
    (p := (m:ℝ)⁻¹) (.inl hu.ne')
  have hd := (h.const_mul (-2*(m:ℝ))).exp
  convert hd using 1
  · rfl
  unfold damping gain
  rw [Real.rpow_sub_one hu.ne']
  field_simp

theorem damping_bound (hA : 0 < A) (hr : 0 < r) (ht : t ≤ 0) (h : 1-t ≤ r^2) :
    (damping m A r (t-r^2))⁻¹ ≤ loss m A := by
  unfold damping loss gain
  rw [← Real.exp_neg,Real.exp_le_exp,neg_mul,neg_mul,neg_neg]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ (by positivity)) (by positivity)
  · exact div_nonneg (mul_nonneg hA.le (by nlinarith)) (sq_nonneg _)
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h hA.le]

theorem damping_small (hA : 0 < A) (ht : t ≤ 0) : damping m A r t ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hg : 0 ≤ gain m A r t :=
    Real.rpow_nonneg (div_nonneg (mul_nonneg hA.le (by linarith)) (sq_nonneg _)) _
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) hg

end ScalarSpread
end AncientKRF
end
