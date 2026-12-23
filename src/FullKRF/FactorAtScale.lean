import FullKRF.FactorFrame
import FullKRF.BlockScale

/-! # A normalized pointed factor at an arbitrary limiting scalar curvature including zero -/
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

namespace PointedFactor


variable (A : PointedFactor.{u} n κ)

theorem unit_simple : Simple A.curv := by
  change Simple (operator A.unitMetric A.p)
  rw [unit_operator]
  exact A.simple _

include A in
theorem one_div_ne : 1/(n:ℝ) ≠ 0 := by
  have hn : 0 < n := by have := A.lower; omega
  positivity

def atScale (s : ℝ) : Rigidity.Block (Space n) := by
  let : NeZero n := A.nz
  exact Rigidity.Block.scaled (B := A.unitForm) (R := A.curv) (c := 1/n)
    (A.unit_tensor A.p) A.one_div_ne (A.unitMetric.pos A.p) A.unit_simple s

theorem atScale_B (s : ℝ) : (A.atScale s).B = A.unitForm := rfl
theorem atScale_R (s : ℝ) : (A.atScale s).R = s • A.curv := rfl

theorem atScale_scalar (s : ℝ) : (A.atScale s).scalar = s := by
  change s * (1/(n:ℝ)) * (Module.finrank ℝ (Space n) : ℝ) = s
  have hn : 0 < n := by have := A.lower; omega
  unfold Space
  rw [finrank_euclideanSpace_fin,mul_assoc,div_mul_cancel₀ _ (by positivity),mul_one]

end PointedFactor

end Paper
end AncientKRF
end
