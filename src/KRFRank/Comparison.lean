import KRFFactor.UniformRicci
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence

/-! # Uniform comparison of the large and small Ricci directions -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF.Backward
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}


open DifferentialGeometry.Geometry.Metric.Convergence

/-- A fixed positive lower bound in either metric gives a uniform positive
lower bound for the other metric, without fixing the direction in advance. -/
theorem compare_scaled {G : ℕ → SmoothRiemannianMetric I M}
    (hc : MetricCInfConvergenceOnCompacts G g g) {K : Set M} (hK : IsCompact K)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ v : TangentSpace I x, v ≠ 0 →
      (a * (G i).inner x v v ≤ ricciTensor (G i) x v v →
        a/4 * g.inner x v v < ricciTensor g x v v) ∧
      (a * g.inner x v v ≤ ricciTensor g x v v →
        a/4 * (G i).inner x v v < ricciTensor (G i) x v v) := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let ε := min (1 / (2*(n+1))) (a / (960 * n + 1))
  have he : 0 < ε := by unfold ε; positivity
  have hd : n * ε ≤ 1/2 := by
    have hg := (le_div_iff₀ (by positivity : 0 < 2*(n+1))).mp
      (show ε ≤ 1 / (2*(n+1)) from min_le_left _ _)
    linarith
  have hhalf : ε ≤ 1/2 := by
    have hg := (le_div_iff₀ (by positivity : 0 < 2*(n+1))).mp
      (show ε ≤ 1 / (2*(n+1)) from min_le_left _ _)
    nlinarith only [hg,mul_nonneg hn he.le]
  have hb : 240 * n * ε < a/4 := by
    have hl : ε ≤ a / (960 * n + 1) := min_le_right _ _
    have hm := (le_div_iff₀ (by positivity : 0 < 960 * n + 1)).mp hl
    linarith
  obtain ⟨N,hN⟩ := hc K hK 2 ε he
  filter_upwards [eventually_ge_atTop N] with i hi x hx v hv
  have hjet (j : ℕ) (hj : j ≤ 2) : metricDerivNorm j (G i) g g x ≤ ε :=
    (CovariantDerivative.derivNorm_le_sup hK hj (G i) g g hx).trans (hN i hi).le
  have hg := g.pos x v hv
  have hm := metricQuadFormDiff_le_metricDerivNorm (G i) g g x v
  change |(G i).inner x v v - g.inner x v v| ≤ n * metricDerivNorm 0 (G i) g g x *
    g.inner x v v at hm
  have hh := hm.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (hjet 0 (by decide)) hn).trans hd) hg.le)
  have hr := abs_ricci_difference_bound_of_small_metric_derivatives (G i) g x ε
    hhalf hjet v v
  rw [mul_assoc,Real.mul_self_sqrt hg.le] at hr
  have hp := mul_lt_mul_of_pos_right hb hg
  change 240 * ↑(Module.finrank ℝ E) * ε * g.inner x v v < _ at hp
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hh).1 ha.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hh).2 ha.le
  constructor
  · intro h
    linarith only [hp,(abs_le.mp hr).2,h,h₁]
  · intro h
    linarith only [hp,(abs_le.mp hr).1,h,h₂,mul_pos ha hg]

end AncientKRF.Backward
end
