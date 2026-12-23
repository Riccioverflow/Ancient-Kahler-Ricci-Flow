import KRFComplex.Intrinsic
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence

/-! # Taming by the nearby Kähler forms on compact sets -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence
namespace AncientKRF.Parallel
set_option maxHeartbeats 1100000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {l : Filter ℕ} [l.NeBot] {G : ℕ → SmoothRiemannianMetric I M}
  {g R : SmoothRiemannianMetric I M} {J : TangentJ I M} {K : ℕ → TangentJ I M}

variable [CompleteSpace E] [LocallyCompactSpace H]

omit [LocallyCompactSpace H] [I.Boundaryless] in
theorem metric_error (hc : MetricCInfConvergenceOnCompacts G g g)
    {S : Set M} (hS : IsCompact S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ S, ∀ v : TangentSpace I x,
      |(G i).inner x v v - g.inner x v v| ≤ ε * g.inner x v v := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let δ := ε / (n+1)
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := hc _ hS 0 δ hd
  filter_upwards [eventually_ge_atTop N] with i hi x hx v
  have hjet : metricDerivNorm 0 (G i) g g x ≤ δ :=
    (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup hS
      (Nat.le_refl 0) (G i) g g hx).trans (hN i hi).le
  have hu : n * δ ≤ ε := by
    have hh : δ * (n+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  exact (metricQuadFormDiff_le_metricDerivNorm (G i) g g x v).trans
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hjet hn).trans hu)
      (metric_inner_self_nonneg _ _ _))

theorem SmoothCharts.defect (h : SmoothCharts K J)
    (hc : MetricCInfConvergenceOnCompacts G g g)
    {S : Set M} (hS : IsCompact S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ S, ∀ v : TangentSpace I x,
      (G i).inner x (K i x v - J x v) (K i x v - J x v) ≤ ε * g.inner x v v := by
  filter_upwards [h.intrinsic g hS (Real.sqrt_pos.mpr (half_pos he)),
    metric_error hc hS zero_lt_one] with i hi hi' x hx v
  have hd := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hi x hx v) 2
  rw [Real.sq_sqrt (metric_inner_self_nonneg _ _ _),mul_pow,Real.sq_sqrt (half_pos he).le,
      Real.sq_sqrt (metric_inner_self_nonneg _ _ _)] at hd
  have hu := (abs_le.mp (hi' x hx (K i x v - J x v))).2
  linarith only [hd,hu]

/-- The two endomorphisms have uniformly positive pairing on the original
metric unit sphere. Orthogonality is only needed for the limit structure. -/
theorem SmoothCharts.tames (h : SmoothCharts K J)
    (hc : MetricCInfConvergenceOnCompacts G g g) (hk : IsKahler g J)
    {S : Set M} (hS : IsCompact S) :
    ∀ᶠ i in atTop, ∀ x ∈ S, ∀ v : TangentSpace I x,
      (1/4:ℝ) * g.inner x v v ≤ (G i).inner x (K i x v) (J x v) := by
  filter_upwards [h.defect hc hS (by norm_num : (0:ℝ) < 1/4),
    metric_error hc hS (by norm_num : (0:ℝ) < 1/4)] with i hi hi' x hx v
  have hl := (abs_le.mp (hi' x hx (J x v))).1
  rw [hk.orthogonal x v v] at hl
  have hd := hi x hx v
  simp only [map_sub,sub_apply,(G i).symm x (J x v) (K i x v)] at hd
  linarith only [hd,hl,metric_inner_self_nonneg (G i) x (K i x v)]

end AncientKRF.Parallel
end
