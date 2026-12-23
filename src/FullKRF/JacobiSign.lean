import FullKRF.RicciTraceBound
import FullKRF.RicciAction

/-! # Ricci invariance and the sign of every Jacobi eigenvalue -/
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


theorem deriv_ric (hp : ParallelCurvature G) (a b u v : 𝒯) :
    ricciTensor G x (ℛ a b u) v + ricciTensor G x u (ℛ a b v) = 0 := by
  have ht := invariant_trace (operator G x) (anti G x) (invariant hp) a b u v
  rw [trace_ricEnd,trace_ricEnd] at ht
  exact ht

theorem eigen_ge (hp : ParallelCurvature G) (hr : RealPropagation.RicNonneg G x)
    (v u : 𝒯) (hu : u ≠ 0) (c : ℝ) (hc : ℛ u v v = c • u) : 0 ≤ c := by
  obtain ⟨e,_,he,_⟩ := hr.eigenframe
  have hs := norm_sum hp e he u v
  have hh := deriv_ric hp u v u v
  have hn := hr u
  rw [metricRicciAt_apply_eq_ricciTensor] at hn
  rw [hc,map_smul,smul_apply,smul_eq_mul] at hs
  rw [hc,map_smul,smul_eq_mul] at hh
  by_contra! h
  have hz := hs.trans (show c * ricciTensor G x u u - ricciTensor G x (ℛ u v u) v ≤ 0 by
    linarith only [hh,mul_nonpos_of_nonpos_of_nonneg h.le hn])
  have zero : operator G x u v = 0 := by
    apply e.ext
    intro i
    have hi := Finset.single_le_sum (f := fun j =>
      G.inner x (ℛ u v (e j)) (ℛ u v (e j)))
      (fun _ _ => metric_inner_self_nonneg G x _) (Finset.mem_univ i)
    by_contra he'
    exact (not_lt_of_ge (hi.trans hz)) (G.pos x _ he')
  exact smul_ne_zero h.ne hu (hc.symm.trans (DFunLike.congr_fun zero v))

end CurvatureTrace

end Paper
end AncientKRF
end
