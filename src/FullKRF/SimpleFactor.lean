import FullKRF.FactorTensor
import FullKRF.InvariantPairs
import FullKRF.MarkedFlows

/-! # The curvature operators of an irreducible marked compact factor act irreducibly at every point -/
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

open CurvatureTrace
namespace PointedFactor

theorem simple (A : PointedFactor.{u} n κ) (x : A.X) :
    Rigidity.Simple (operator A.g x) := by
  let : NeZero n := A.nz
  let : SimplyConnectedSpace A.X := A.block.simply
  have hn : NoCompactSplit (A.F.S.metric (-1)) := by
    obtain ⟨_,ha,he⟩ := A.at_minus_one
    rw [he]
    exact noSplit_scale A.irr ha
  have ht : (-1:ℝ) < 0 := by norm_num
  intro W hw
  apply hn.irreducible A.sol ht x
  refine invariant_pairs (A.sol.kahler (-1) ht.le) ?_ (A.generates_J x hw)
  rw [A.earlier_curvature]
  exact hw

end PointedFactor

theorem MarkedFactors.simple {m : ℕ} {D : MarkedFactors G J m}
    (hd : ProductMarking J m κ D) (h : D.HasFlows b) (p : M)
    (i : Fin D.count) (x : (D.B i).X) : Rigidity.Simple (operator (D.B i).g x) := by
  rw [← MarkedFactors.pointed_metric hd h p i]
  exact (MarkedFactors.pointed hd h p i).simple x

end Paper
end AncientKRF
end
