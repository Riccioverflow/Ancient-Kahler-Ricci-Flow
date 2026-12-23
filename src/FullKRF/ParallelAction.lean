import FullKRF.ModelParallel
import KRFRank.CurvatureSlots

/-! # Curvature acts trivially on a parallel Riemann tensor -/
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


theorem parallel_action (hp : ParallelCurvature G) (a b u v z w : 𝒯) :
    metricRm04At G x (vec4 (ℛ a b u) v z w) +
      metricRm04At G x (vec4 u (ℛ a b v) z w) +
      metricRm04At G x (vec4 u v (ℛ a b z) w) +
      metricRm04At G x (vec4 u v z (ℛ a b w)) = 0 := by
  have h₁ : metricNabla0S G (metricRm04 G) = 0 := DFunLike.ext _ _ hp
  have h₂ : metricNabla0S G (metricNabla0S G (metricRm04 G)) = 0 := by
    rw [h₁]
    exact covStep_zero G 5
  have hr := slot_ricci_identity G (metricRm04 G) x a b (vec4 u v z w)
  rw [h₂,curvatureAction0SAt] at hr
  have hh : ∑ i, metricRm04At G x (Function.update (vec4 u v z w) i
      (ℛ a b (vec4 u v z w i))) = 0 := by
    simpa only [slot_rm13,oneFormAtSlot0S_apply,neg_eq_zero,sub_zero,
      ContMDiffSection.coe_zero,Pi.zero_apply,zero_apply,metricRm04_apply] using hr.symm
  have h0 (t : 𝒯) : Function.update (vec4 (I := 𝓡 n) u v z w) 0 t =
      (vec4 (I := 𝓡 n) t v z w) := by funext i; fin_cases i <;> rfl
  have h1 (t : 𝒯) : Function.update (vec4 (I := 𝓡 n) u v z w) 1 t =
      (vec4 (I := 𝓡 n) u t z w) := by funext i; fin_cases i <;> rfl
  have h2 (t : 𝒯) : Function.update (vec4 (I := 𝓡 n) u v z w) 2 t =
      (vec4 (I := 𝓡 n) u v t w) := by funext i; fin_cases i <;> rfl
  have h3 (t : 𝒯) : Function.update (vec4 (I := 𝓡 n) u v z w) 3 t =
      (vec4 (I := 𝓡 n) u v z t) := by funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_four] at hh
  rw [h0,h1,h2,h3] at hh
  exact hh

end CurvatureTrace

end Paper
end AncientKRF
end
