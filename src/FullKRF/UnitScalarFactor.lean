import FullKRF.SimpleFactor
import FullKRF.RealFlowCover

/-! # Normalize a marked factor to scalar one and retain its curvature action and complex structure -/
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

open Symmetry CurvatureTrace Rigidity

namespace PointedFactor
variable (A : PointedFactor.{u} n κ)

abbrev unitMetric := scaleMetric A.scalar A.positive A.g

theorem unit_kahler : IsKahler A.unitMetric A.J :=
  (A.sol.kahler 0 le_rfl).scale A.positive

theorem unit_parallel : ParallelCurvature A.unitMetric :=
  ((symmetry_of_hermitian A.block.symmetric (le_refl 0)).scale _ A.positive).parallel

theorem unit_operator (x : A.X) : operator A.unitMetric x = operator A.g x :=
  operator_scale _ _ A.positive

theorem unit_tensor (x : A.X) :
    SymmetricData (A.unitMetric.inner x).toBilinForm (operator A.unitMetric x) (1/n) := by
  refine ⟨⟨skew _ x,anti _ x,cyclic _ x⟩,invariant A.unit_parallel,?_⟩
  intro v w
  rw [trace_ricEnd]
  change ricciTensor (scaleMetric _ _ A.g) x v w = 1/n * A.unitMetric.inner x v w
  rw [ricciTensor_scaleMetric,A.einstein x v w,scaleMetric_inner]
  ring

end PointedFactor

end Paper
end AncientKRF
end
