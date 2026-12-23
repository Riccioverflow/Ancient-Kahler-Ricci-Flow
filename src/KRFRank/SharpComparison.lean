import KRFRank.Comparison

/-! # Stability of strict Ricci lower bounds with arbitrary loss -/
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


theorem lower_approximation {G : ℕ → SmoothRiemannianMetric I M}
    (hc : MetricCInfConvergenceOnCompacts G g g) {K : Set M} (hK : IsCompact K)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hric : ∀ x ∈ K, ∀ v, b * g.inner x v v ≤ ricciTensor g x v v) :
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ v, a * (G i).inner x v v ≤ ricciTensor (G i) x v v := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let ε := min (1/2) ((b-a)/((240+a)*n+1))
  have hε : 0 < ε := by unfold ε; have := sub_pos.mpr hab; positivity
  have hε' : ε ≤ 1/2 := min_le_left _ _
  have hd : (240+a)*n*ε ≤ b-a := by
    have h₀ := (le_div_iff₀ (by positivity : 0 < (240+a)*n+1)).mp
      (show ε ≤ (b-a)/((240+a)*n+1) from min_le_right _ _)
    linarith only [hε,h₀]
  obtain ⟨N,hN⟩ := hc K hK 2 ε hε
  filter_upwards [eventually_ge_atTop N] with i hi x hx v
  by_cases hv : v = 0
  · simp [hv]
  have hjet (j : ℕ) (hj : j ≤ 2) : metricDerivNorm j (G i) g g x ≤ ε :=
    (CovariantDerivative.derivNorm_le_sup hK hj (G i) g g hx).trans (hN i hi).le
  have hg := g.pos x v hv
  have hm := metricQuadFormDiff_le_metricDerivNorm (G i) g g x v
  change |(G i).inner x v v - g.inner x v v| ≤ n * metricDerivNorm 0 (G i) g g x *
    g.inner x v v at hm
  have hh := hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hjet 0 (by decide)) hn) hg.le)
  have hr := abs_ricci_difference_bound_of_small_metric_derivatives (G i) g x ε
    hε' hjet v v
  rw [mul_assoc,Real.mul_self_sqrt hg.le] at hr
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hh).2 ha
  have h₂ := mul_le_mul_of_nonneg_right hd hg.le
  dsimp only [n] at h₁ h₂
  linarith only [h₁,h₂,(abs_le.mp hr).1,hric x hx v]

end AncientKRF.Backward
end
