import FullKRF.RicciTraceBound

/-! # Component bounds in a Ricci eigenframe for locally symmetric metrics -/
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

theorem component (hp : ParallelCurvature G) (e : Module.Basis ι ℝ 𝒯)
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0) (ρ : ι → ℝ)
    (hρ : ∀ i, ricEndoRaisedFib G x (e i) = ρ i • e i)
    (hr : ∀ i, 0 ≤ ρ i) (ht : ∑ i, ρ i = metricScalarAt G x) (i j k l : ι) :
    |metricRm04At G x (vec4 (e i) (e j) (e k) (e l))| ≤ 2 * metricScalarAt G x := by
  let A := ℛ (e i) (e j)
  let S := ∑ p, G.inner x (A (e p)) (A (e p))
  have hn (p : ι) : 0 ≤ G.inner x (A (e p)) (A (e p)) := metric_inner_self_nonneg G x _
  have le (p : ι) : G.inner x (A (e p)) (A (e p)) ≤ S :=
    Finset.single_le_sum (f := fun p => G.inner x (A (e p)) (A (e p)))
      (fun p _ => hn p) (Finset.mem_univ p)
  have hS := (hn i).trans (le i)
  have cs (p q : ι) : |G.inner x (e q) (A (e p))| ≤ Real.sqrt S := by
    have h := Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt G x (e q) (A (e p))
    rw [he q q,ite_eq_left rfl,Real.sqrt_one,one_mul] at h
    exact h.trans (Real.sqrt_le_sqrt (le p))
  have lr (p : ι) : ρ p ≤ metricScalarAt G x :=
    (Finset.single_le_sum (f := ρ) (fun q _ => hr q) (Finset.mem_univ p)).trans_eq ht
  have hb : S ≤ (2 * metricScalarAt G x) * Real.sqrt S := by
    refine (norm_sum_eigen hp e he ρ hρ i j).trans ?_
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (cs j i))
      (add_nonneg (hr i) (hr j))).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [lr i,lr j]) (Real.sqrt_nonneg S)
  change |metricRm04StandardAt G x (e i) (e j) (e k) (e l)| ≤ _
  rw [eq_inner_riem]
  refine (cs k l).trans ?_
  have hn' := (hr i).trans (lr i)
  nlinarith only [hb,Real.sq_sqrt hS,hn',Real.sqrt_nonneg S]

end CurvatureTrace

end Paper
end AncientKRF
end
