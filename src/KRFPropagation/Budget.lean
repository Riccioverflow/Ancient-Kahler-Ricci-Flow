import KRFPropagation.Clock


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

namespace Propagation
open Harnack Harnack.Height Harnack.Jets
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

set_option maxHeartbeats 950000

/-- The moving front is linear in the square root of backward time. -/
def speed (P K C : ℝ) := 2 * (12*P + 36 + K*(C+32*144+1))

theorem speed_ge {P K C : ℝ} (hp : 0 ≤ P) (hk : 0 ≤ K) (hc : 0 ≤ C) :
    1 ≤ speed P K C := by
  unfold speed
  linarith [show 0 ≤ K*(C+(32:ℝ)*144+1) by positivity]

theorem cost_bound {P B d u z q : ℝ} (hp : 0 ≤ P) (hd : 0 < d) (hb : d ≤ B)
    (hu : 1 ≤ u) (hh : profile u ≤ 3) (hz : -(P/d) ≤ B*z) (hq : q ≤ (B⁻¹)^2) :
    (-B)*(4*(u-1)^3*z-12*(u-1)^2*q) ≤ (12*P+36)/d ∧
    (-B)^2*(16*((u-1)^3)^2*q) ≤ 144 := by
  have hp' : 0 < B := hd.trans_le hb
  have h₂ := (small_pow hu 2 (by decide)).trans hh
  have h₃ := (small_pow hu 3 (by decide)).trans hh
  have hn : 0 ≤ (u-1)^3 := pow_nonneg (sub_nonneg.mpr hu) _
  have hx : B*q ≤ 1/d := by
    calc
      _ ≤ B*(B⁻¹)^2 := by gcongr
      _ = 1/B := by field_simp
      _ ≤ 1/d := by gcongr
  constructor
  · have h1 := mul_le_mul (neg_le_neg hz) h₃ hn (by linarith [show 0 ≤ P/d by positivity])
    have h2 := mul_le_mul hx h₂ (sq_nonneg _) (by positivity)
    rw [neg_neg] at h1
    rw [show (12*P+36)/d = 12*(P/d)+36*(1/d) by ring]
    linarith only [h1,h2]
  · have h1 : B^2*q ≤ 1 := (mul_le_mul_of_nonneg_left hq (sq_nonneg B)).trans_eq (by field_simp)
    have h2 := mul_le_mul h1 (pow_le_pow_left₀ hn h₃ 2) (sq_nonneg _) zero_le_one
    linarith only [h2]

theorem contradiction {P K C d w R u q : ℝ}
    (hk : 0 < K) (hc : 0 ≤ C) (hd : 0 < d) (hw : 0 < w) (ha : R*w^2 = 1)
    (hb : R ≤ K^2/d^2)
    (hu : u ≤ -(speed P K C/2)/d + (12*P+36)/d)
    (hq : q ≤ 144) (hm : -2*w*u ≤ C + 32*q) : False := by
  have hr : d ≤ K*w := by
    have j := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hb) (sq_nonneg w)
    have hh : d^2 ≤ (K*w)^2 := by nlinarith only [j,congrArg (· * d^2) ha]
    nlinarith [mul_pos hk hw]
  have hn : u ≤ -(K*(C+32*144+1))/d := hu.trans_eq (by unfold speed; ring)
  have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hd).mp hn) hw.le
  have h2 := mul_le_mul_of_nonneg_right hr (show 0 ≤ C+32*144+1 by positivity)
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hm hd.le,
    mul_le_mul_of_nonneg_left hq hd.le,hd,mul_nonneg hc hd.le]

end Propagation
end AncientKRF
