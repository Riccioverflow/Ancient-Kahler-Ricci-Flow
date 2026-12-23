import FullKRF.WindowScalar
import FullKRF.WindowObstruction

/-! # Uniform bound on backward scalar growth in a controlled rescaling -/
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


namespace FiniteKahler

/-- One finite observation window suffices to rule out a drop of a fixed
size. The earlier comparison time can vary with the flow. -/
theorem decline_index (n : ℕ) [NeZero n] (κ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, ∀ P : FiniteSample.{u} n κ 4 i, ∀ s ∈ Icc (-depth n) 0,
      P.rescaled.scalar s P.p ≤ P.rescaled.scalar 0 P.p + ε := by
  by_contra! h
  choose D s hs hbad using h
  let B := FiniteSample.sequence D (by norm_num)
  obtain ⟨c⟩ := B.extract
  let : ConnectedSpace c.P.M := c.connected
  have hn : B.Noncollapsing := FiniteSample.noncollapsed D _
  obtain ⟨i,hi⟩ := (c.uniform_scalar (neg_neg_of_pos (depth_pos n)) c.P.basepoint
    (ε/2) (by positivity)).exists
  have hl := hi (s (c.index i)) (hs _)
  have hr := hi 0 ⟨neg_nonpos.mpr (depth_pos n).le,le_rfl⟩
  rw [c.center] at hl hr
  have hm : c.S.scalar (s (c.index i)) c.P.basepoint ≤ c.S.scalar 0 c.P.basepoint :=
    (c.data hn).terminal_upper (c.data hn).past_bounds (hs _).2 _ _
  have hf : (B.S (c.index i)).scalar 0 (B.point (c.index i)) + ε <
      (B.S (c.index i)).scalar (s (c.index i)) (B.point (c.index i)) :=
    hbad (c.index i)
  linarith [(abs_lt.mp hl).2,(abs_lt.mp hr).1]

end FiniteKahler
end Paper
end AncientKRF
end
