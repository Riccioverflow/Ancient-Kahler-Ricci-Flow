import FullKRF.WindowEndpoint
import FullKRF.FiniteSample
import FullKRF.Growth
import FullKRF.Blowups

/-! # Excluding controlled unit curvature far behind the terminal slice -/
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

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : WindowSequence.{u} n κ}

namespace WindowExtraction
variable (c : WindowExtraction B)

theorem centered (ht : t ≤ 0) :
    Tendsto (fun i => (B.S (c.index i)).scalar t (B.point (c.index i)))
      atTop (𝓝 (c.S.scalar t c.P.basepoint)) := by
  simpa only [c.center] using c.scalar_converges ht c.P.basepoint

theorem value (ht : t ≤ 0) (hv : ∀ i, (B.S i).scalar t (B.point i) = b) :
    c.S.scalar t c.P.basepoint = b :=
  tendsto_nhds_unique (c.centered ht)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (hv _).symm))

theorem upper_center : c.S.scalar 0 c.P.basepoint ≤ B.bound := by
  apply le_of_tendsto (c.centered le_rfl)
  filter_upwards with i
  apply B.upper _ 0 ⟨by simp, le_rfl⟩
  change riemannianEDistOf _ _ _ ≤ _
  rw [riemannianEDistOf_self]
  exact bot_le

end WindowExtraction

/-- The estimate is uniform over the manifolds, not just for a fixed flow. -/
theorem no_deep_samples [NeZero n] (D : ∀ i, FiniteSample.{u} n κ 4 i)
    (hv : ∀ i, (D i).rescaled.scalar (-depth n) (D i).p = 1) : False := by
  let B := FiniteSample.sequence D (by norm_num)
  obtain ⟨c⟩ := B.extract
  let : ConnectedSpace c.P.M := c.connected
  have hn : B.Noncollapsing := FiniteSample.noncollapsed D _
  apply no_deep_unit (c.solution hn) c.P.basepoint (t := -depth n)
  · unfold depth
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact c.value (neg_nonpos.mpr (depth_pos n).le) hv
  · exact c.upper_center

end Paper
end AncientKRF
end
