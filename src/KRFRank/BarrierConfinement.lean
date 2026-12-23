import KRFRank.BarrierData

/-! # Compact confinement of the first possible contact -/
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
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace ParabolicComparison
open Harnack hiding clock
open Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 2000000

set_option backward.isDefEq.respectTransparency false

open Propagation

variable {K D P ε : ℝ} {m : ℕ}


variable {a b η : ℝ} {d Q : ℝ → M → ℝ}

theorem early (K : ℝ) (hb : b < 0) (he : 0 < η) :
    ∃ a ≤ b, K^4 < η * clock a := by
  let z := K^4 / η
  have hz : 0 ≤ z := by unfold z; positivity
  have ha : b - z^2 ≤ b := sub_le_self _ (sq_nonneg z)
  refine ⟨_,ha,?_⟩
  rw [mul_comm,← div_lt_iff₀ he]
  have hc := clock_sq (ha.trans hb.le)
  change z < _
  nlinarith [clock_pos (ha.trans hb.le)]

omit [TopologicalSpace M] [T2Space M] in
theorem at_contact (ht : t ≤ 0) (_he : 0 < η)
    (hq : Q t x ≤ (K^2 / clock t^2)^2)
    (hc : η * barrier m D d t x ≤ Q t x) :
    η * clock t * profile (ratio D d t x)^(2^m:ℕ) ≤ K^4 := by
  have hp := clock_pos ht
  have hh := hc.trans hq
  unfold barrier at hh
  field_simp at hh
  linarith only [hh]

omit [TopologicalSpace M] [T2Space M] in
theorem confined (ht : t ≤ 0) (ha : a ≤ t) (hd : 0 < D) (he : 0 < η)
    (hq : Q t x ≤ (K^2 / clock t^2)^2)
    (hc : η * barrier m D d t x ≤ Q t x) :
    d t x ≤ (K^4/η+1)*(D*clock a) := by
  have hh := at_contact ht he hq hc
  have hu := one_le (ratio D d t x)
  have hp : profile (ratio D d t x) ≤ K^4/η := by
    rw [le_div_iff₀ he,mul_comm]
    apply le_trans _ hh
    have hn : 1 ≤ (2^m:ℕ) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact mul_le_mul (le_mul_of_one_le_right he.le (clock_ge ht))
      (by simpa only [pow_one] using pow_le_pow_right₀ hu hn)
      (zero_le_one.trans hu) (mul_pos he (clock_pos ht)).le
  have hr : ratio D d t x ≤ K^4/η + 1 := (controls _).trans (by linarith only [hp])
  rw [ratio,inv_mul_eq_div,div_le_iff₀ (mul_pos hd (clock_pos ht))] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (clock_anti ha) hd.le) (by positivity))

end ParabolicComparison
end AncientKRF
end
