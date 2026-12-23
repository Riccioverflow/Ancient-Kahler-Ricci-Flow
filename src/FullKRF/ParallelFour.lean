import FullKRF.TangentOperator
import FullKRF.CurvatureStabilizer

/-! # Curvature annihilates every parallel covariant tensor of rank four -/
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


local notation "B₄" => Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 4

theorem parallel_four {B : Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 4}
    (h₁ : metricNabla0S G B = 0) (a b u v z w : 𝒯) :
    B x (vec4 (ℛ a b u) v z w) +
      B x (vec4 u (ℛ a b v) z w) +
      B x (vec4 u v (ℛ a b z) w) +
      B x (vec4 u v z (ℛ a b w)) = 0 := by
  have h₂ : metricNabla0S G (metricNabla0S G B) = 0 := by
    rw [h₁]
    exact covStep_zero G 5
  have hr := slot_ricci_identity G B x a b (vec4 u v z w)
  rw [h₂,curvatureAction0SAt] at hr
  have hh : ∑ i, B x (Function.update (vec4 u v z w) i
      (ℛ a b (vec4 u v z w i))) = 0 := by
    simpa only [slot_rm13,oneFormAtSlot0S_apply,neg_eq_zero,sub_zero,
      ContMDiffSection.coe_zero,Pi.zero_apply,zero_apply] using hr.symm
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

theorem fixes_of_parallel {B : Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 4}
    {T : Rigidity.Operator (TangentSpace (𝓡 n) x)}
    (h₁ : metricNabla0S G B = 0)
    (hB : ∀ u v z w : 𝒯, B x (vec4 u v z w) = G.inner x (T u v z) w)
    (a b : 𝒯) : Rigidity.Fixes T (operator G x a b) := by
  intro u v
  apply LinearMap.ext
  intro z
  apply FormPower.metric_test G
  intro w
  change G.inner x (ℛ a b (T u v z) - T u v (ℛ a b z)) w =
    G.inner x (T (ℛ a b u) v z + T u (ℛ a b v) z) w
  rw [map_sub,map_add,sub_apply,add_apply]
  have h := parallel_four h₁ a b u v z w
  simp only [hB] at h
  have hs : G.inner x (ℛ a b (T u v z)) w + G.inner x (T u v z) (ℛ a b w) = 0 :=
    riemannOp_metric_skew G x a b _ _
  linarith only [hs,h]

end CurvatureTrace

end Paper
end AncientKRF
end
