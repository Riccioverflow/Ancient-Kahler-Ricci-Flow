import FullKRF.Complete
import FullKRF.VolumeLimit
import FullKRF.Upper
import FullKRF.Growth

/-! # The shifted limit is a κ-solution and contradicts scalar evolution -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable [T2Space (TangentBundle (𝓡 n) M)]
variable {B : Blowups J κ}
namespace Extract
variable (c : Extract B) [NeZero n] [ConnectedSpace M]

theorem kappa (hb : b < 0) : (c.interiorFlow hb).KappaSolution c.complex κ := by
  refine ⟨fun t ht => c.kahler (add_nonpos hb.le ht),
    fun t ht => c.bk (add_nonpos hb.le ht),⟨8 * (n:ℝ)^2,by positivity,?_⟩,
    fun t ht => c.noncollapse_of_complete (add_nonpos hb.le ht)
      (c.complete_slice (add_nonpos hb.le ht))⟩
  intro t ht x
  have ht' := add_nonpos hb.le ht
  have h := (pointwise_pinching (c.kahler ht') x (c.bk ht' x)).2
  rw [finrank_euclideanSpace_fin] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (c.upper ht' x)
    (by positivity : 0 ≤ 2 * (n:ℝ)^2)).trans_eq (by ring))

include c in
theorem impossible : False := by
  let : ConnectedSpace c.P.M := c.connected
  have hb : (-1:ℝ) < 0 := by norm_num
  apply no_deep_unit (c.kappa hb) c.P.basepoint (t := 1-depth n)
  · unfold depth
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · change c.S.scalar (-1 + (1-depth n)) c.P.basepoint = 1
    rw [show (-1:ℝ) + (1-depth n) = -depth n by ring]
    exact c.normalized
  · exact c.upper (add_nonpos hb.le le_rfl) c.P.basepoint

end Extract

end Paper
end AncientKRF
end
