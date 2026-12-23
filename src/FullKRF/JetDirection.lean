import FullKRF.TangentJet
import FullKRF.FrameLifts

/-! # A compact factor direction, expressed in the ambient reference coordinates -/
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

open CurvatureTrace Rigidity
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

open PointedFactor

namespace Rigidity.Jet
variable {d k : ℕ} {A : PointedFactor.{u} d κ} {C : PointedFactor.{u} k b}
    {g h : Jet (Space n)} {s : ℝ}

structure Direction (g : Jet (Space n)) (A : PointedFactor.{u} d κ) (s : ℝ) where
  L : Space d →ₗ[ℝ] Space n
  P : Space n →ₗ[ℝ] Space d
  left : ∀ v, P (L v) = v
  adj : ∀ v w, g.B (L v) w = A.unitForm v (P w)
  contract : ∀ v, A.unitForm (P v) (P v) ≤ g.Q v
  projection : ∀ v w z, P (g.R v w z) = s • A.curv (P v) (P w) (P z)
  inclusion : ∀ v w z, g.R v w (L z) = L (s • A.curv (P v) (P w) z)
  proj_J : ∀ v, P (g.J v) = A.complex (P v)
  lift_J : ∀ v, L (A.complex v) = g.J (L v)

namespace Direction
variable (U : Direction g A s) (W : Direction h C t)

theorem iso (v w : Space d) : g.B (U.L v) (U.L w) = A.unitForm v w := by
  rw [U.adj,U.left]

theorem sq (v : Space d) : g.Q (U.L v) = A.unitForm v v := U.iso _ _

def component : Space d →ₗ[ℝ] Space k := W.P.comp U.L

theorem component_apply (v : Space d) : U.component W v = W.P (U.L v) := rfl

theorem adjoint_difference (v : Space d) (w : Space k) :
    C.unitForm (U.component W v) w - A.unitForm v (W.component U w) =
    h.B (U.L v) (W.L w) - g.B (U.L v) (W.L w) := by
  have hc : C.unitForm (U.component W v) w = C.unitForm w (U.component W v) :=
    C.unitMetric.symm C.p _ _
  rw [hc,h.symm,W.adj,U.adj]
  rfl

end Direction
end Rigidity.Jet

end Paper
end AncientKRF
end
