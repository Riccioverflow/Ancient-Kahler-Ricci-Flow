import FullKRF.SpreadScale

/-! # A continuous lower barrier on a growing family of balls -/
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

/-- The cut is constant near the pole and vanishes beyond level two. -/
def cut (z : ℝ) := max (2-profile z) 0

def bump (N : ℕ) (P a q c : ℝ) (d : ℝ → M → ℝ) (t : ℝ) (x : M) :=
  weight N a q c t * (cut (level P a q d t x))^2

theorem cut_bounds (z : ℝ) : cut z ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _,max_le (by linarith [Harnack.Height.one_le z]) zero_le_one⟩

theorem cut_flat {z : ℝ} (hz : z ≤ 1) : cut z = 1 := by
  rw [cut,flat hz]; norm_num

theorem cut_lt {z : ℝ} (hz : 0 < cut z) : z < 2 := by
  by_contra! h
  have he : 1 ≤ (z-1)^4 := one_le_pow₀ (by linarith)
  unfold cut at hz
  rw [high (by linarith : 1 ≤ z),max_eq_right (by linarith)] at hz
  exact lt_irrefl _ hz

theorem weight_pos (N : ℕ) (hc : 0 < c) (hq : 0 < q) (ha : a ≤ t) :
    0 < weight N a q c t := div_pos hc (pow_pos (span_pos hq ha) _)

omit [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] in
theorem inside {d : ℝ → M → ℝ} (hp : 0 ≤ P) (hq : 0 < q) (ha : a ≤ t)
    (hz : 0 < cut (level P a q d t x)) : d t x ≤ 2*((2*P+1)*width a q t) := by
  have hw := width_pos hq ha
  have hl := cut_lt hz
  rw [level,unit,inv_mul_eq_div,div_lt_iff₀ (by positivity)] at hl
  have hd : 0 ≤ drift P a t :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (clock_anti ha))
  linarith

variable [ConnectedSpace M]

omit [BoundarylessManifold I M] in
theorem level_cont (F : AncientFlow I M) (o x : M) (hp : 0 ≤ P)
    (hq : 0 < q) (ha : a ≤ t) (ht : t < 0) :
    ContinuousAt (fun z : ℝ × M => level P a q (radius F.S o) z.1 z.2) (t,x) := by
  have hu := (unit_deriv hp hq ha).continuousAt
  have hd := (drift_deriv P a ht.le).continuousAt
  exact (hu.comp (f := Prod.fst) continuousAt_fst).mul
    ((hd.comp (f := Prod.fst) continuousAt_fst).add (radius_cont F o x ht))

set_option maxHeartbeats 3000000 in
omit [BoundarylessManifold I M] in
theorem bump_cont (F : AncientFlow I M) (o x : M) (N : ℕ) (c : ℝ) (hp : 0 ≤ P)
    (hq : 0 < q) (ha : a ≤ t) (ht : t < 0) :
    ContinuousAt (fun z : ℝ × M => bump N P a q c (radius F.S o) z.1 z.2 -
      F.S.scalar z.1 z.2) (t,x) := by
  have hc : Continuous cut := (continuous_const.sub profile_cont).max continuous_const
  have hs : ContinuousAt (fun z : ℝ × M => F.S.scalar z.1 z.2) (t,x) :=
    F.onPast.scalarCont.continuousAt (prod_mem_nhds (Iic_mem_nhds ht) univ_mem)
  unfold bump
  apply ContinuousAt.sub _ hs
  exact ((weight_deriv N c hq ha).continuousAt.comp (f := Prod.fst) continuousAt_fst).mul
    ((hc.continuousAt.comp (level_cont F o x hp hq ha ht)).pow 2)

omit [I.Boundaryless] [BoundarylessManifold I M] [ConnectedSpace M] in
theorem center (F : AncientFlow I M) (o : M) (N : ℕ) (c : ℝ) (hp : 0 ≤ P)
    (hq : 0 < q) (ha : a ≤ t) (ht : t ≤ 0) :
    bump N P a q c (radius F.S o) t o = weight N a q c t := by
  have hw := width_pos hq ha
  have hl : level P a q (radius F.S o) t o ≤ 1 := by
    rw [level,unit,inv_mul_eq_div,div_le_iff₀ (by positivity),radius,riemannianEDistOf_self,
      ENNReal.toReal_zero]
    linarith [drift_le hp hq ha ht]
  rw [bump,cut_flat hl,one_pow,mul_one]

end ScalarSpread
end AncientKRF
end
