import KRFRank.PairTest

/-! # Orthogonality of a maximizing negative direction -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I


omit [CompleteSpace E] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [FiniteDimensional ℝ E] in
theorem weight_nonneg (g : SmoothRiemannianMetric I M) (x : M) (u v : TangentSpace I x) :
    0 ≤ weight g x u v := by
  have hn (w : TangentSpace I x) : 0 ≤ g.inner x w w := by
    by_cases hz : w = 0
    · simp [hz]
    exact (g.pos _ w hz).le
  exact add_nonneg (hn u) (hn v)

theorem test_orth (hk : IsKahler g J) {c : ℝ} (hc : 0 < c)
    (hw : weight g x u v = 1) (hm : onPair J x u v (metricRm04 g x) = c)
    (hb : ∀ y z, onPair J x y z (metricRm04 g x) ≤ c * weight g x y z ^ 2) :
    g.inner x u v = 0 := by
  have h := hk.identities x
  rw [onPair_rm] at hm
  have k (r : ℝ) : 0 ≤ 2 * (r*r) + (4*g.inner x u v)*r + 0 := by
    have he := hb (u+r • v) (v+r • u)
    rw [onPair_rm,h.boost (paperRm_smul g x),← mul_neg,hm,mul_comm _ c] at he
    have hy := (mul_le_mul_iff_right₀ hc).mp he
    have hl : 1-r^2 ≤ weight g x (u+r • v) (v+r • u) := by
      by_contra! hf
      exact (not_lt_of_ge hy) (sq_lt_sq' (by linarith [weight_nonneg g x (u+r • v) (v+r • u)]) hf)
    unfold weight at hw hl
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,g.symm x v u] at hl
    linarith only [hl,hw,congrArg (r^2 * ·) hw]
  have hd := discrim_le_zero k
  unfold discrim at hd
  nlinarith only [hd,sq_nonneg (g.inner x u v)]

theorem test_orth_J (hk : IsKahler g J) {c : ℝ} (hc : 0 < c)
    (hw : weight g x u v = 1) (hm : onPair J x u v (metricRm04 g x) = c)
    (hb : ∀ y z, onPair J x y z (metricRm04 g x) ≤ c * weight g x y z ^ 2) :
    g.inner x u (J x v) = 0 := by
  apply test_orth hk hc _ _ hb
  · unfold weight at hw ⊢
    rwa [hk.orthogonal]
  · have h := hk.identities x
    rw [onPair_rm,difference,h.b_J,h.b_J_right,h.b_J_right]
    rw [onPair_rm,difference] at hm
    exact hm

end AncientKRF.TwoPlanes
end
