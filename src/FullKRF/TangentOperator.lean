import FullKRF.ParallelAction
import FullKRF.TraceBound
import FullKRF.RotateAlong

/-! # The parallel Riemann tensor as an invariant map into skew endomorphisms -/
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


def operator (G : SmoothRiemannianMetric (𝓡 n) M) (x : M) :
    TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] Module.End ℝ (TangentSpace (𝓡 n) x) where
  toFun a := (riemannOp (metricCov G) x a).toLinearMap₁₂
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by rw [map_smul]; rfl

theorem anti (G : SmoothRiemannianMetric (𝓡 n) M) (x : M)
    (u v : TangentSpace (𝓡 n) x) : operator G x u v = -operator G x v u := by
  apply LinearMap.ext
  intro z
  exact riemannOp_swap (metricCov G) x u v z

theorem skew (G : SmoothRiemannianMetric (𝓡 n) M) (x : M)
    (u v : TangentSpace (𝓡 n) x) : Skew (G.inner x).toBilinForm (operator G x u v) :=
  fun z w => eq_neg_of_add_eq_zero_left (riemannOp_metric_skew G x u v z w)

theorem cyclic (G : SmoothRiemannianMetric (𝓡 n) M) (x : M)
    (a b c : TangentSpace (𝓡 n) x) :
    operator G x a b c + operator G x b c a + operator G x c a b = 0 := by
  apply FormPower.metric_test G
  intro w
  rw [G.symm x _ w,G.symm x 0 w,map_add,map_add,map_zero]
  have ha := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule G x)
  have hi : metricRm04StandardAt G x a b c w + metricRm04StandardAt G x b c a w +
      metricRm04StandardAt G x c a b w = 0 := ha.bianchi a b c w
  simp only [eq_inner_riem] at hi
  exact hi

theorem invariant (hp : ParallelCurvature G) : Invariant (operator G x) := by
  intro a b u v
  apply LinearMap.ext
  intro z
  apply FormPower.metric_test G
  intro w
  rw [G.symm x _ w,G.symm x _ w]
  change G.inner x w (ℛ a b (ℛ u v z) - ℛ u v (ℛ a b z)) =
    G.inner x w (ℛ (ℛ a b u) v z + ℛ u (ℛ a b v) z)
  rw [map_sub,map_add]
  have hi (a b c d : 𝒯) : metricRm04At G x (vec4 a b c d) = G.inner x d (ℛ a b c) :=
    eq_inner_riem G x a b c d
  have h := parallel_action hp a b u v z w
  simp only [hi] at h
  have hs : G.inner x (ℛ a b w) (ℛ u v z) + G.inner x w (ℛ a b (ℛ u v z)) = 0 :=
    riemannOp_metric_skew G x a b w (ℛ u v z)
  linarith only [hs,h]

end CurvatureTrace

end Paper
end AncientKRF
end
