import FullKRF.ChartDirection
import FullKRF.DirectionLimits

/-! # The list of compact directions in a chart, with no missing curvature contribution -/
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
open TensorNorm
namespace ChartPoint
variable {e : ℕ → ℝ} {q : ∀ i, ChartPoint.{u} n m κ (e i)}
    (A : alignment q) (hA : A.Fixed)


def frame (j : Fin A.k) (i : ℕ) :
    LeafFrame (A.ref j) (q i).P.P (q i).model.p (A.idx i j) :=
  LeafFrame.make (A.marked i) (A.flows i) (A.fixed i j) (A.frame hA j i)

abbrev dir (j : Fin A.k) (i : ℕ) := (q i).direction (frame A hA j i)

theorem different (j k : Fin A.k) (hne : j ≠ k) (i : ℕ) (x : Space (A.dim j))
    (y : Space (A.dim k)) (z : Space n) :
    (q i).jet.R ((dir A hA j i).L x) ((dir A hA k i).L y) z = 0 :=
  (q i).cross (frame A hA j i) (frame A hA k i) (fun h => hne ((A.idx i).injective h)) x y z

theorem sum_curv (i : ℕ) (u v w : Space n) :
    let z := (q i).jet.R u v w
    (q i).jet.Q z = ∑ j, (A.ref j).unitForm
      ((dir A hA j i).P z) ((dir A hA j i).P z) := by
  let p := q i
  let z := p.jet.R u v w
  have ht : p.tangent z =
      operator p.model.H p.model.p (p.tangent u) (p.tangent v) (p.tangent w) :=
    p.P.D.model_R _ _ _ _
  have hh : p.jet.Q z = ∑ j, p.P.P.part j p.model.p (p.tangent z) (p.tangent z) := by
    change p.jet.B z z = _
    rw [show p.jet.B z z = p.model.H.inner p.model.p (p.tangent z) (p.tangent z)
      from p.P.D.model_B _ _ _,ht]
    exact p.marked.curv_sum p.model.p (p.tangent u) (p.tangent v) (p.tangent w) _
  refine hh.trans ?_
  symm
  apply Fintype.sum_equiv (A.idx i)
  intro j
  exact (frame A hA j i).part _ _

end ChartPoint
end Overlap

end Paper
end AncientKRF
end
