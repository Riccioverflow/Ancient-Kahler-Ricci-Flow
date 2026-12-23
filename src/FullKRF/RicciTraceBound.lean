import FullKRF.TangentOperator
import FullKRF.RicNonneg

/-! # Ricci controls the squared norm of the curvature endomorphism -/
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


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_ricEnd (G : SmoothRiemannianMetric (𝓡 n) M) (x : M)
    (u v : TangentSpace (𝓡 n) x) :
    LinearMap.trace ℝ _ (ricEnd (operator G x) u v) = ricciTensor G x u v := by
  rw [ricciTensor_apply]
  congr 1
  exact LinearMap.ext (fun t => ricEnd_apply _ (anti G x) u v t)

theorem norm_sum (hp : ParallelCurvature G) (e : Module.Basis ι ℝ 𝒯)
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0) (u v : 𝒯) :
    ∑ k, G.inner x (ℛ u v (e k)) (ℛ u v (e k)) ≤
      ricciTensor G x (ℛ u v v) u - ricciTensor G x (ℛ u v u) v := by
  have h := action_bound (G.inner x).toBilinForm (operator G x) e he (G.pos x)
    (skew G x) (anti G x) (invariant hp) (cyclic G x) u v
  rw [trace_ricEnd,trace_ricEnd] at h
  exact h

theorem norm_sum_eigen (hp : ParallelCurvature G) (e : Module.Basis ι ℝ 𝒯)
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0) (ρ : ι → ℝ)
    (hρ : ∀ i, ricEndoRaisedFib G x (e i) = ρ i • e i) (i j : ι) :
    ∑ k, G.inner x (ℛ (e i) (e j) (e k)) (ℛ (e i) (e j) (e k)) ≤
      (ρ i + ρ j) * G.inner x (e i) (ℛ (e i) (e j) (e j)) := by
  refine (norm_sum hp e he (e i) (e j)).trans_eq ?_
  have hh (k : ι) (z : 𝒯) : ricciTensor G x z (e k) = ρ k * G.inner x (e k) z := by
    rw [ricciTensor_symm,← inner_ricEndoRaisedFib,hρ,map_smul,smul_apply,
      smul_eq_mul]
  have hs : G.inner x (ℛ (e i) (e j) (e i)) (e j) =
      -G.inner x (e i) (ℛ (e i) (e j) (e j)) := skew G x (e i) (e j) (e i) (e j)
  rw [hh,hh,G.symm x (e j) (ℛ (e i) (e j) (e i)),hs]
  ring

end CurvatureTrace

end Paper
end AncientKRF
end
