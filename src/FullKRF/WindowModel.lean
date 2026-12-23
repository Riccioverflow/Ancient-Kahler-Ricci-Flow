import FullKRF.WindowPointed
import FullKRF.WindowObstruction
import FullKRF.ModelEntry

/-! # The terminal metric in a noncompact normalized limit lies in the model class -/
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
variable (c : WindowExtraction B) [NeZero n] {m : ℕ}

theorem model (hn : B.Noncollapsing) (hx : ∀ i, NoncompactSpace (B.M i))
    (hd : n = 2*m) (hv : ∀ i, (B.S i).scalar 0 (B.point i) = 1) :
    InKahlerModels (c.S.metric 0) c.complex m κ := by
  let : ConnectedSpace c.P.M := c.connected
  let : NoncompactSpace c.P.M := c.noncompact hx
  exact (c.data hn).model_of_normalized hd (p := c.P.basepoint) (c.value le_rfl hv)

end WindowExtraction

end Paper
end AncientKRF
end
