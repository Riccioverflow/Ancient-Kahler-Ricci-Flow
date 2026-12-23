import KRFRank.NullRotation
import KRFRank.PairResult

/-! # A scalar test detecting strict positivity of real sectional curvature -/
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


/-- The squared metric pairings with both directions in the second complex line. -/
def overlap (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (x : M) (u v : TangentSpace I x) : ℝ :=
  (g.inner x u v)^2 + (g.inner x u (J x v))^2

/-- The deficit from W² is D plus four times the overlap. -/
def testValue (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (x : M) (u v : TangentSpace I x) : ℝ :=
  onPair J x u v (metricRm04 g x) + (weight g x u v ^ 2 - 4 * overlap g J x u v)

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem value_scale (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    (x : M) (u v : TangentSpace I x) (r : ℝ) :
    testValue g J x (r • u) (r • v) = r^4 * testValue g J x u v := by
  unfold testValue
  rw [onPair_scale,weight_scale]
  simp only [overlap,map_smul,smul_apply,smul_eq_mul]
  ring

theorem value_boost (hk : IsKahler g J) (x : M) (u v : TangentSpace I x) (r : ℝ) :
    testValue g J x (u + r • v) (v + r • u) = (1-r^2)^2 * testValue g J x u v := by
  have h := hk.identities x
  have hi : g.inner x v (J x u) = -g.inner x u (J x v) := by
    rw [g.symm,Harnack.kahler_skew hk]
  unfold testValue
  rw [onPair_rm,onPair_rm,h.boost (paperRm_smul g x)]
  simp only [weight,overlap,map_add,add_apply,map_smul,smul_apply,smul_eq_mul,g.symm x v u,
    self_J_orth hk,hi]
  ring

theorem value_orth (hk : IsKahler g J) {c : ℝ} (hc : 0 < c)
    (hw : weight g x u v = 1) (hm : testValue g J x u v = c)
    (hb : ∀ y z, testValue g J x y z ≤ c * weight g x y z ^ 2) :
    g.inner x u v = 0 := by
  have k (r : ℝ) : 0 ≤ 2 * (r*r) + (4*g.inner x u v)*r + 0 := by
    have he := hb (u+r • v) (v+r • u)
    rw [value_boost hk,hm,mul_comm _ c] at he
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

theorem value_orth_J (hk : IsKahler g J) {c : ℝ} (hc : 0 < c)
    (hw : weight g x u v = 1) (hm : testValue g J x u v = c)
    (hb : ∀ y z, testValue g J x y z ≤ c * weight g x y z ^ 2) :
    g.inner x u (J x v) = 0 := by
  apply value_orth hk hc _ _ hb
  · unfold weight at hw ⊢
    rwa [hk.orthogonal]
  · have h := hk.identities x
    rw [testValue,onPair_rm,difference,h.b_J,h.b_J_right,h.b_J_right]
    rw [testValue,onPair_rm,difference] at hm
    unfold weight overlap at hm ⊢
    rw [hk.orthogonal,hk.square,map_neg,neg_sq]
    linarith only [hm]

end AncientKRF.TwoPlanes
end
