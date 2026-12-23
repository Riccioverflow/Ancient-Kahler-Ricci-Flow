import FullKRF.InteriorPair
import FullKRF.JetDirection

/-! # The actual coordinate expression of a compact model direction -/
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

namespace ChartPoint
variable (p : ChartPoint.{u} n m κ ε) {d : ℕ} {b : ℝ}
    {i : Fin p.P.P.count} {A : PointedFactor.{u} d b}
    (U : LeafFrame A p.P.P p.model.p i)

def direction : Jet.Direction p.jet A (p.P.P.s i) where
  L := p.tangent.symm.toLinearMap.comp U.lift
  P := U.proj.comp p.tangent.toLinearMap
  left v := by
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,U.left]
  adj v w := by
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,tangent,jet,ModelChart.model_B,
      LinearEquiv.apply_symm_apply]
    exact U.adjoint _ _
  contract v := by
    unfold Jet.Q jet
    rw [ModelChart.model_B]
    exact U.contract _
  projection v w z := by
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,tangent,jet,ModelChart.model_R]
    exact U.projection _ _ _
  inclusion v w z := by
    apply p.tangent.injective
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,tangent,jet,ModelChart.model_R,
      LinearEquiv.apply_symm_apply]
    exact U.inclusion _ _ _
  proj_J v := by
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,tangent,jet,ModelChart.model_J]
    exact U.proj_J p.marked _
  lift_J v := by
    apply p.tangent.injective
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,tangent,jet,ModelChart.model_J,
      LinearEquiv.apply_symm_apply]
    exact U.lift_J _

theorem cross {k : ℕ} {c : ℝ} {C : PointedFactor.{u} k c}
    {j : Fin p.P.P.count} (W : LeafFrame C p.P.P p.model.p j) (hne : i ≠ j)
    (x : Space d) (y : Space k) (z : Space n) :
    p.jet.R ((p.direction U).L x) ((p.direction W).L y) z = 0 := by
  apply p.tangent.injective
  simp only [map_zero,direction,LinearMap.comp_apply,LinearEquiv.coe_coe,tangent,jet,
    ModelChart.model_R,LinearEquiv.apply_symm_apply]
  exact U.mixed W p.marked hne _ _ _

end ChartPoint
end Overlap

end Paper
end AncientKRF
end
