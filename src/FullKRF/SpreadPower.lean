import FullKRF.SpreadScale

/-! # Power law obtained by spreading a spatial lower bound -/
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
  {g : SmoothRiemannianMetric I M}

namespace ScalarSpread
open RealPropagation
open Propagation
open Harnack hiding clock penalty
open Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 1100000
variable [SigmaCompactSpace M] {F : AncientFlow I M} {K a b L B T : ℝ}

variable {q w P Z A c : ℝ} {N : ℕ}

/-- Start on a ball of radius proportional to the dimensionless scalar
curvature times the parabolic length scale. -/
def seed (a R D : ℝ) := ((1-a) * R / D * clock a)^2

variable {D R : ℝ}

theorem seed_bounds (ha : a ≤ 0) (hr : 0 < R) (hd : (1-a)*R ≤ D) :
    seed a R D ∈ Ioc (0:ℝ) (1-a) := by
  have hv : 0 < 1-a := by linarith
  have hD := (mul_pos hv hr).trans_le hd
  have hp := clock_pos ha
  constructor
  · unfold seed; positivity
  · unfold seed
    refine (pow_le_pow_left₀ (by positivity : 0 ≤ (1-a)*R/D*clock a)
      (mul_le_of_le_one_left hp.le ((div_le_one hD).mpr hd)) 2).trans_eq (clock_sq ha)

theorem small_ball (ha : a ≤ 0) (hr : 0 < R) (hD : 0 < D) (hL : 0 < L)
    (hd : 4*(2*P+1)*L ≤ D)
    (hdist : r ≤ 2*((2*P+1)*width a (seed a R D) a))
    (hz : |Z-R| ≤ L/(clock a)^3 * r) :
    R/2 ≤ Z := by
  have hv : 0 < 1-a := by linarith
  have hp := clock_pos ha
  have hm := hz.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  rw [width,span,sub_self,add_zero,seed,Real.sqrt_sq (by positivity)] at hm
  have he : L / (clock a)^3 * (2*((2*P+1)*((1-a)*R/D*clock a))) ≤ R/2 := by
    rw [← clock_sq ha]
    field_simp
    nlinarith only [hd]
  linarith only [(abs_le.mp (hm.trans he)).1]

theorem power (ha : a ≤ b) (hb : b ≤ 0) (hr : 0 < R)
    (hd : (1-a)*R ≤ D) (N : ℕ)
    (h : weight N a (seed a R D) (R/2 * (seed a R D)^N) b ≤ Z) :
    ((1-a)*R)^(2*N+1) ≤ (2*(2*D^2)^N) * (1-a) * Z := by
  have h₀ := ha.trans hb
  have hv : 0 < 1-a := by linarith
  have hD := (mul_pos hv hr).trans_le hd
  obtain ⟨hp,hq⟩ := seed_bounds h₀ hr hd
  have hw := span_pos hp ha
  have he : span a (seed a R D) b ≤ 2*(1-a) := by unfold span; linarith
  have hg : (R/2) * (seed a R D)^N / (2*(1-a))^N ≤ Z :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hw.le he N)).trans h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hg (by positivity))
  rw [pow_succ,pow_mul,seed,mul_pow _ (clock a),clock_sq h₀,div_pow,
    mul_pow (2:ℝ) (D^2) N,mul_pow (2:ℝ) (1-a) N,mul_pow _ (1-a) N,div_pow]
  field_simp

end ScalarSpread
end AncientKRF
end
