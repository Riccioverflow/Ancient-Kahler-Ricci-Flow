import FullKRF.EigenComponents
import FullKRF.ModelAffine

/-! # Pointwise pinching from parallel curvature and nonnegative Ricci -/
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
namespace CurvatureTrace
variable {x : M}
local notation "𝒯" => TangentSpace (𝓡 n) x
local notation "ℛ" => riemannOp (metricCov G) x


local notation "𝔼" => EuclideanSpace ℝ (Fin n)

omit [SigmaCompactSpace M] in
theorem pointwise (hp : ParallelCurvature G) (hr : RealPropagation.RicNonneg G x) :
    rmNorm G x ≤ 2 * (n : ℝ)^2 * metricScalarAt G x := by
  obtain ⟨e,ρ,he,hρ,hr,ht⟩ := hr.eigenframe
  have components (m : Fin 4 → Fin (Module.finrank ℝ 𝔼)) :
      |metricRm04At G x (fun p => e (m p))| ≤ 2 * metricScalarAt G x := by
    have w : (fun p => e (m p)) = vec4 (I := 𝓡 n) (e (m 0)) (e (m 1)) (e (m 2)) (e (m 3)) := by
      funext i
      fin_cases i <;> rfl
    rw [w]
    exact component hp e he ρ hρ hr ht _ _ _ _
  have hs : 0 ≤ metricScalarAt G x := ht ▸ Finset.sum_nonneg (fun i _ => hr i)
  apply bound_of_squared hs
  have bound := normSq0S_le_card_of_orthonormal_component_bound
    (I := 𝓡 n) G e he (metricRm04At G x) (2 * metricScalarAt G x) components
  simpa only [Fintype.card_fun,Fintype.card_fin,finrank_euclideanSpace_fin, Nat.cast_pow] using bound

end CurvatureTrace

variable {m : ℕ}
theorem InKahlerModels.bound (h : InKahlerModels G J m κ) (x : M) :
    rmNorm G x ≤ 2 * (n:ℝ)^2 := by
  have hr : RealPropagation.RicNonneg G x := by
    intro v
    rw [metricRicciAt_apply_eq_ricciTensor]
    exact h.ricci x v
  simpa only [h.1 x,mul_one] using CurvatureTrace.pointwise h.parallel hr

end Paper
end AncientKRF
end
