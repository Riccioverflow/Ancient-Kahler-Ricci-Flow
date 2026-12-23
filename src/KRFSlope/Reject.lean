import KRFSlope.Growth
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}


namespace Infinity
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open Set Filter Harnack Harnack.Height
open scoped Topology
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
  {p : M} [SigmaCompactSpace M] [ConnectedSpace M]
  {h : EternalKappaSolution S J κ}

variable [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)]

/-- No tail of these selected centers admits a uniform positive Ricci
lower bound in the original metrics. -/
theorem degenerates (B : Train J κ) (d : Steady.Reduction B.S B.h B.p)
    (u : Slow B) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, ¬ Slope.Lower (B.S.metric (B.time i)) (B.center i) a := by
  obtain ⟨η,hη,hg⟩ := Slope.growth d ha
  have he : Tendsto (fun i => 2 * tolerance (B.σ i)) atTop (𝓝 0) := by
    simpa using (tolerance_zero.comp B.mono.tendsto_atTop).const_mul (2:ℝ)
  filter_upwards [he.eventually (Iio_mem_nhds hη), B.mono.tendsto_atTop.eventually
    (eventually_ge_atTop 1)] with i hi hj
  have ht : 0 ≤ B.time i := (Nat.cast_nonneg _).trans (B.sel.late _)
  have hr : 1 ≤ radius B.S B.p (B.time i) (B.center i) :=
    le_trans (by exact_mod_cast hj : (1:ℝ) ≤ B.σ i) (B.sel.far _)
  exact fun h' => ((u i).trans hi).not_ge (hg _ ht _ hr h')

/-- At the new time zero the scale is the same positive constant Q for
the entire sequence. -/
theorem scaled_degenerates (B : Train J κ) (d : Steady.Reduction B.S B.h B.p)
    (u : Slow B) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, ¬ Slope.Lower ((B.term i).metric 0) (B.center i) a := by
  filter_upwards [degenerates B d u (mul_pos ha B.pos)] with i hi
  intro hl
  apply hi
  intro v
  have t := hl v
  change a * (level B.S B.p * (B.S.metric (B.time i+0/B.Q)).inner (B.center i) v v) ≤
    ricciTensor (scaleMetric _ B.pos (B.S.metric (B.time i+0/B.Q))) (B.center i) v v at t
  rw [← metricRicciAt_apply_eq_ricciTensor,ricci_scale, metricRicciAt_apply_eq_ricciTensor,
    zero_div,add_zero,← mul_assoc] at t
  exact t

end Infinity
end AncientKRF
