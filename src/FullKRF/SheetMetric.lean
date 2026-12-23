import FullKRF.SheetDerivative
import FullKRF.LargeOpen

/-! # Openness of the set where a fixed target factor carries over half the squared speed -/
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

open PointedFactor CurvatureTrace Rigidity
open DifferentialGeometry.Geometry.Curvature.Bounds
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace Overlap
variable {n m : ℕ} {κ ε : ℝ}
namespace Interior
variable {p : Interior.{u} n m κ ε} {i : Fin p.P.P.count} {j : Fin p.Q.P.count}
    {δ a r : ℝ}
namespace Sheet
variable (D : Sheet p i)

variable (u : (p.P.P.B i).X) (v w : Space (p.P.P.B i).d)

theorem source_metric :
    (D.point u).src.metric i v w = (p.P.P.B i).g.inner u v w := by
  change (p.P.P.B i).g.inner (p.P.P.proj i (D.point u).src.model.p) v w = _
  rw [D.at_source]

theorem ambient_metric :
    (D.point u).total i v = p.Q.D.H.inner (D.map u)
      (mfderiv (𝓡 (p.P.P.B i).d) (𝓡 n) D.map u v)
      (mfderiv (𝓡 (p.P.P.B i).d) (𝓡 n) D.map u v) := by
  change p.Q.D.H.inner (D.point u).tgt.model.p ((D.point u).along i v)
    ((D.point u).along i v) = _
  rw [← D.at_target,D.deriv]

theorem part_metric (j : Fin p.Q.P.count) :
    (D.point u).part i j v = (p.Q.P.B j).g.inner (D.toFactor j u)
      (mfderiv (𝓡 (p.P.P.B i).d) (𝓡 (p.Q.P.B j).d) (D.toFactor j) u v)
      (mfderiv (𝓡 (p.P.P.B i).d) (𝓡 (p.Q.P.B j).d) (D.toFactor j) u v) := by
  change (p.Q.P.B j).g.inner (p.Q.P.proj j (D.point u).tgt.model.p)
    ((D.point u).projected i j v) ((D.point u).projected i j v) = _
  rw [← D.at_target,D.projected_deriv]
  rfl

theorem large_open (j : Fin p.Q.P.count) :
    IsOpen {u : (p.P.P.B i).X | (D.point u).Large i j} := by
  have he := isOpen_large_derivative (p.P.P.B i).g (p.Q.P.B j).g (D.smooth_proj j)
  convert he using 1
  ext x
  simp only [Set.mem_ofPred_eq,Large,D.source_metric,D.part_metric]
  rfl

end Sheet
end Interior
end Overlap

end Paper
end AncientKRF
end
