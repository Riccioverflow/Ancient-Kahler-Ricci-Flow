import FullKRF.ChartScalar
import FullKRF.TangentOperator

/-! # Curvature error in the reference norm on a normalized chart -/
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

open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.Convergence.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.Curvature.Bounds
open CurvatureTrace

namespace ModelChart
omit [SigmaCompactSpace M]
variable {m : ℕ} {ε : ℝ} {x : M} (D : ModelChart G J x m κ ε)

theorem two_jets (he : ε ≤ 1/2) (z : D.C.U) (j : ℕ) (hj : j ≤ 2) :
    metricDerivNorm j D.C.pulled D.C.reference D.C.reference z ≤ ε := by
  have hd : 2 ≤ ⌊D.η⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [le_inv_comm₀ (by norm_num) D.C.positive]
    norm_num
    linarith [D.le]
  have hb (y : D.C.U) : D.C.errorSq y ≤ D.η^2 :=
    (le_add_of_nonneg_left (D.C.complexSq_nonneg _ _ _)).trans (D.error y)
  exact (D.C.derivative hb z j (hj.trans hd)).trans D.le

theorem jet_curv (he : ε ≤ 1/2) (hn : (n:ℝ)*ε ≤ 1/2) (z : D.C.U)
    (u v w : TangentSpace (𝓡 n) z) :
    let a := operator D.C.pulled z u v w - operator D.C.reference z u v w
    D.C.reference.inner z a a ≤ riemannDiffC 2 ε ε ^ 2 *
      D.C.reference.inner z u u * D.C.reference.inner z v v * D.C.reference.inner z w w := by
  have hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)*ε ≤ 1/2 := by
    rwa [finrank_euclideanSpace_fin]
  have h := metricUniformEquivalentOn_singleton_two_of_metricDerivNorm_le
    D.C.reference D.C.pulled z hs (D.two_jets he z 0 (by decide))
  have hb (k : ℕ) (hk : k+1 ≤ 2) :
      MetricCovDerivOrderBoundOn {z} (k+1) D.C.pulled D.C.reference ε := by
    intro y hy
    have hz : y = z := hy
    subst y
    rw [← metricDerivNorm_succ_eq_metricCovDerivNorm D.C.reference D.C.pulled _ k]
    exact D.two_jets he z _ hk
  exact riemannDiff_gJet_le D.C.reference D.C.pulled h (hb 0 (by decide)) (hb 1 (by decide))
    (mem_singleton z) u v w

end ModelChart

end Paper
end AncientKRF
end
