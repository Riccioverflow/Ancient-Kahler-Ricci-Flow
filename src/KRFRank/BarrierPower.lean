import KRFPropagation.Clock
import KRFPropagation.Polynomial

/-! # Iterated squares of a positive scalar supersolution -/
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

set_option maxHeartbeats 2000000

set_option backward.isDefEq.respectTransparency false

open Propagation


omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem repeated_square {a δ ε : ℝ} (j : ScalarJet S t x f r) (hp : 0 ≤ f t x)
    (hj : (δ - ε) * f t x ≤ a * r)
    (hg : a * slopeSq (S.metric t) (f t) x ≤ ε * (f t x)^2) (m : ℕ) :
    ∃ v : ℝ, ScalarJet S t x (fun s y => (f s y)^(2^m:ℕ)) v ∧
      ((2:ℝ)^m * δ - 4^m * ε) * (f t x)^(2^m:ℕ) ≤ a * v ∧
      a * slopeSq (S.metric t) (fun y => (f t y)^(2^m:ℕ)) x ≤ 4^m * ε * ((f t x)^(2^m:ℕ))^2 := by
  induction m with
  | zero => exact ⟨r,by simpa using j,by simpa using hj,by simpa using hg⟩
  | succ m ih =>
    obtain ⟨v,jv,hv,hv'⟩ := ih
    have js := square jv
    have hs := square_slope jv.reg
    simp only [pow_succ (2:ℕ) m,pow_mul (f _ _) (2^m) 2,pow_succ (2:ℝ) m,pow_succ (4:ℝ) m]
    refine ⟨_,js,?_,?_⟩
    · have hz := pow_nonneg hp (2^m:ℕ)
      linarith only [mul_le_mul_of_nonneg_left hv hz,hv']
    · rw [hs]
      linarith only [mul_le_mul_of_nonneg_left hv' (sq_nonneg ((f t x)^(2^m:ℕ)))]

def rate (u : ℝ) : ℝ := if 2 ≤ u then 1/2 else 0

theorem high_estimate {u a r q ε : ℝ} (hu : 1 ≤ u)
    (hj : u/4 ≤ a * r) (hg : 16 * (a * q) ≤ ε) (hp : 0 ≤ ε) :
    (rate u - ε) * (1 + (u-1)^4) ≤ a * (4*(u-1)^3*r - 12*(u-1)^2*q) ∧
    a * (16*((u-1)^3)^2*q) ≤ ε * (1 + (u-1)^4)^2 := by
  have hz : 0 ≤ u-1 := sub_nonneg.mpr hu
  have hh : (u-1)^2 ≤ 1 + (u-1)^4 := by nlinarith [sq_nonneg ((u-1)^2-1)]
  have hk : rate u * (1+(u-1)^4) ≤ (u-1)^3 * u := by
    unfold rate
    split
    · rename_i h
      have hm := one_le_pow₀ (by linarith : 1 ≤ u-1) (n := 4)
      linarith only [hm,pow_nonneg hz 3]
    · rw [zero_mul]
      exact mul_nonneg (pow_nonneg hz _) (zero_le_one.trans hu)
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left hj (pow_nonneg hz 3)
    have h₂ := mul_le_mul_of_nonneg_left hg (sq_nonneg (u-1))
    have h₃ := mul_le_mul_of_nonneg_left hh hp
    linarith only [h₁,h₂,h₃,hk,mul_nonneg hp (sq_nonneg (u-1))]
  · have he : ((u-1)^3)^2 ≤ (1 + (u-1)^4)^2 := by
      apply pow_le_pow_left₀ (pow_nonneg hz _) _ 2
      simpa only [high hu] using small_pow hu 3 (by decide)
    linarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg ((u-1)^3)),
      mul_le_mul_of_nonneg_left he hp]

end ParabolicComparison
end AncientKRF
end
