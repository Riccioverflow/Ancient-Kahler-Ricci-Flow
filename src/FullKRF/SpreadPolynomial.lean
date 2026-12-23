import FullKRF.RealDetect

/-! # The boundary gradient term controls a squared quartic cutoff -/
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

def cost (P : ℝ) := 4*(P+1)+12
def decay (P : ℝ) := 2*cost P + cost P^2 * (2*P+1)^2

theorem decay_pos (hp : 0 ≤ P) : 0 < decay P := by unfold decay cost; positivity

private theorem absorb {z y V D L : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hy : 0 < y) (he : y = 1-z^4) (hv : 0 < V)
    (hL : 2*D + D^2*V < L) : 2*y*D*V - 32*(z^3)^2 < L*y^2*V := by
  have hb : z^8 ≤ z^6 := pow_le_pow_of_le_one hz hz' (by decide)
  have hh : 2*y*D*V - 32*(z^3)^2 ≤ (2*D+D^2*V)*y^2*V := by
    have h := sq_nonneg (D*V*y - z^4)
    have hu := congrArg (fun r : ℝ => 2*y*D*V*r) (show 1 = y + z^4 by linarith)
    linarith only [h,hb,hu,pow_nonneg hz 6]
  exact hh.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hL (by positivity)) hv)

theorem cutoff_decay {z y d R H : ℝ} (hp : 0 ≤ P) (hz : 0 ≤ z)
    (hz' : z ≤ 1) (hy : 0 < y) (he : y = 1-z^4)
    (hw : 0 < w) (hH : 0 < H) (hd : d = 1/((2*P+1)^2*w))
    (hr : -(P+1)/w ≤ R) (hn : decay P < (N:ℝ)) :
    (- (N:ℝ) * H / w) * y^2 +
      H * (2*y * (0 + -1*(4*z^3*R - 12*z^2*d)) -
        2*((-1:ℝ)^2 * (16*(z^3)^2*d))) < 0 := by
  have hv : 0 < (2*P+1)^2 := by positivity
  have hl : d ≤ 1/w := by
    rw [hd]
    apply div_le_div_of_nonneg_left zero_le_one hw
    exact le_mul_of_one_le_left hw.le (by nlinarith)
  have hC : 0 + -1*(4*z^3*R - 12*z^2*d) ≤ cost P/w := by
    have h₁ : -R ≤ (P+1)/w := by rw [neg_div] at hr; linarith
    have h₂ : z^3*(-R) ≤ (P+1)/w :=
      (mul_le_mul_of_nonneg_left h₁ (pow_nonneg hz 3)).trans
        (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hz hz'))
    have h₃ : z^2*d ≤ 1/w :=
      (mul_le_mul_of_nonneg_left hl (sq_nonneg z)).trans
        (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hz hz'))
    unfold cost
    rw [add_div,mul_div_assoc]
    rw [show (12:ℝ)/w = 12*(1/w) by ring]
    linarith only [h₂,h₃]
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC
    (show 0 ≤ 2*y by positivity)) hH.le
  refine lt_of_le_of_lt (show _ ≤ (- (N:ℝ) * H / w) * y^2 +
    H * (2*y*(cost P/w) - 2*((-1:ℝ)^2*(16*(z^3)^2*d))) by linarith only [h₁]) ?_
  rw [hd]
  have hh := mul_lt_mul_of_pos_left (absorb hz hz' hy he hv hn) hH
  field_simp
  linarith only [hh]

end ScalarSpread
end AncientKRF
end
