import FullKRF.EigenTest
import FullKRF.JacobiSign

/-! # Sectional and bisectional signs for parallel curvature with nonnegative Ricci -/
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
open Symmetry TwoPlanes KahlerIdentities
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open RicciIdentity.Tensor0S
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open TensorNabla
omit [SigmaCompactSpace M]
namespace CurvatureTrace
variable {x : M}
local notation "𝒯" => TangentSpace (𝓡 n) x
local notation "ℛ" => riemannOp (metricCov G) x


theorem jacobi_inner (G : SmoothRiemannianMetric (𝓡 n) M) (x : M)
    (v a b : TangentSpace (𝓡 n) x) :
    G.inner x (ricciEndo G x v v a) b = paperRm G x a v b v := by
  unfold paperRm
  rw [eq_inner_riem,G.symm x v]
  exact eq_neg_of_add_eq_zero_left (by
    rw [G.symm x (ricciEndo G x v v a)]
    exact (add_comm _ _).trans (riemannOp_metric_skew G x a v b v))

theorem sectional (hp : ParallelCurvature G) (hr : RealPropagation.RicNonneg G x)
    (u v : 𝒯) : 0 ≤ paperRm G x u v u v := by
  rw [← jacobi_inner]
  refine test_eigen (ricciEndo G x v v) ?_ (eigen_ge hp hr v) u
  intro a b
  rw [G.symm x a,jacobi_inner,jacobi_inner]
  have ha := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule G x)
  exact congrArg Neg.neg (ha.pair_swap a v b v)

theorem bisectional (hp : ParallelCurvature G) (hr : RealPropagation.RicNonneg G x)
    (k : IsKahler G J) : BKAt G J x := by
  apply (complexBK_iff (k.identities x)).mpr
  intro a b
  rw [(k.identities x).b_sectional]
  exact add_nonneg (sectional hp hr _ _) (sectional hp hr _ _)

end CurvatureTrace

end Paper
end AncientKRF
end
