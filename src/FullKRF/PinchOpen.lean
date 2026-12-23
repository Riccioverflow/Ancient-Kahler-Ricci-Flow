import FullKRF.RealRicci
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.RicciLowerBound
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence

/-! # Pinching near a compact Einstein limit, with arbitrarily small loss -/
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

omit [SigmaCompactSpace M] in
theorem strict_lower_of_limit {g : ℕ → SmoothRiemannianMetric (𝓡 n) M}
    {H : SmoothRiemannianMetric (𝓡 n) M}
    (hc : MetricCPConvergenceOn univ 2 g G H) [CompactSpace M]
    (he : ∀ x (v : TangentSpace (𝓡 n) x), ricciTensor G x v v = 1/2 * G.inner x v v)
    {c : ℝ} (hp : 0 ≤ c) (hlt : c < 1/2) :
    ∀ᶠ i in atTop, ∀ x (v : TangentSpace (𝓡 n) x),
      c * (g i).inner x v v ≤ ricciTensor (g i) x v v := by
  let A := c + 240 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)
  have ha : 0 ≤ A := by unfold A; positivity
  let ε := min (1/2 : ℝ) ((1/2-c)/(A+1))
  have heps : 0 < ε := by unfold ε; exact lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by positivity))
  have hb : c * (1+ε) + 240 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) * ε ≤ 1/2 := by
    have hm := (le_div_iff₀ (by positivity : 0 < A+1)).mp
      (show ε ≤ (1/2-c)/(A+1) from min_le_right _ _)
    unfold A at hm
    linarith
  obtain ⟨N,hN⟩ := (hc.change_reference isCompact_univ G) ε heps
  filter_upwards [eventually_ge_atTop N] with i hi
  intro x v
  exact ricciTensor_lower_bound_of_small_metric_derivatives (g i) G x
    (show ε ≤ 1/2 from min_le_left _ _) hp
    (fun a ha => (CovariantDerivative.derivNorm_le_sup isCompact_univ ha (g i) G G
      (mem_univ x)).trans (hN i hi).le)
    (fun w => (he x w).ge) hb v

def Pinched (G : SmoothRiemannianMetric (𝓡 n) M) (δ : ℝ) : Prop :=
  ∀ x (v : TangentSpace (𝓡 n) x),
    δ * metricScalarAt G x * G.inner x v v ≤ ricciTensor G x v v

theorem pinched_of_limit {g : ℕ → SmoothRiemannianMetric (𝓡 n) M}
    {H : SmoothRiemannianMetric (𝓡 n) M}
    (hc : MetricCPConvergenceOn univ 2 g G H) [CompactSpace M]
    (he : ∀ x (v : TangentSpace (𝓡 n) x), ricciTensor G x v v = 1/2 * G.inner x v v)
    (hs : ∀ x, metricScalarAt G x = 3/2)
    {δ : ℝ} (hp : 0 < δ) (hlt : δ < 1/3) :
    ∀ᶠ i in atTop, Pinched (g i) δ := by
  obtain ⟨c,h₁,h₂⟩ := exists_between (show δ * (3/2) < 1/2 by linarith)
  have hcpos : 0 < c := by linarith
  let ε := c/δ - 3/2
  have hε : 0 < ε := sub_pos.mpr ((lt_div_iff₀ hp).mpr (by linarith))
  have hu := Metric.tendstoUniformlyOn_iff.mp (hc.tendstoUniformlyOn_metricScalarAt
    isCompact_univ) ε hε
  filter_upwards [hu,strict_lower_of_limit hc he hcpos.le h₂] with i hi hbound
  intro x v
  apply le_trans _ (hbound x v)
  apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg (g i) x v)
  have hu' := hi x (mem_univ x)
  rw [Real.dist_eq,hs] at hu'
  unfold ε at hu'
  rw [mul_comm]
  exact (le_div_iff₀ hp).mp (by linarith [abs_lt.mp hu'])

end Paper
end AncientKRF
end
