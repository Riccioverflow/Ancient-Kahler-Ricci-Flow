import KRFDescent.Section
import KRFDescent.Solution

/-! # Joint space-time regularity descends by the smooth slice embedding. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.VectorField

namespace AncientKRF.Descent
open Product
set_option maxHeartbeats 900000
local notation "R" => 𝓘(ℝ,ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]


theorem joint_factor {g : ℝ → SmoothRiemannianMetric I M}
    (j : JointSmooth ⟨fun t => (g t).prod (euclideanMetric (E := ℝ))⟩ univ) :
    JointSmooth ⟨g⟩ univ := by
  apply Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on
  refine Metric.Family.chartGramMatrix_joint_contMDiffOn_of_pullback
    (fun t => (g t).prod (euclideanMetric (E := ℝ))) univ j g
    (fun x => (x,0)) (inclusion_smooth 0) ?_
  intro t _ x u v
  rw [inclusion_deriv 0 x u, inclusion_deriv 0 x v]
  exact (horizontal_pair (g t) x 0 (u,0) v).symm

end AncientKRF.Descent
