import KRFInfinity.Shift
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
/-- Actual pointed time translates of the positive factor, with one parabolic
scale. Reindexing changes only the increasing map into the selected sequence. -/
structure Train (J : TangentJ I M) (κ : ℝ) where
  S : SolutionFamily (I := I) (M := M)
  p : M
  h : EternalKappaSolution S J κ
  peak : ScalarPeak S p
  sel : Selection S p
  σ : ℕ → ℕ
  mono : StrictMono σ

namespace Train
variable (B : Train J κ)

def reindex {τ : ℕ → ℕ} (ht : StrictMono τ) : Train J κ :=
  {B with σ := B.σ ∘ τ, mono := B.mono.comp ht}

def time (i : ℕ) := B.sel.time (B.σ i)
def center (i : ℕ) := B.sel.center (B.σ i)
def Q := level B.S B.p
def term (i : ℕ) := shift B.S (B.time i) B.sel.pos

omit [BoundarylessManifold I M] [I.Boundaryless] [ConnectedSpace M] in
theorem pos : 0 < B.Q := B.sel.pos

omit [BoundarylessManifold I M] [I.Boundaryless] [ConnectedSpace M] in
theorem at_center :
    Tendsto (fun i => (B.term i).scalar 0 (B.center i)) atTop (𝓝 1) := by
  simp only [term,shift_scalar,zero_div,add_zero,time,center]
  have ht := (B.sel.peak.comp B.mono.tendsto_atTop).const_mul (level B.S B.p)⁻¹
  rwa [inv_mul_cancel₀ B.sel.pos.ne'] at ht

omit [BoundarylessManifold I M] in
theorem control (s R : ℝ) (hR : 0 < R) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf ((B.term i).metric 0) (B.center i) R,
      (B.term i).scalar s y < b := by
  have hq := B.sel.pos
  have hsq := Real.sqrt_pos.mpr hq
  have ht := B.sel.nearby B.h B.peak (s / level B.S B.p) (R / Real.sqrt (level B.S B.p))
    (lt_mul_of_one_lt_right hq hb)
  filter_upwards [B.mono.tendsto_atTop.eventually ht] with i hi
  intro y hy
  simp only [term, shift_scalar, time, inv_mul_lt_iff₀ hq]
  apply hi
  change y ∈ riemannianBallOf (scaleMetric _ hq (B.S.metric (B.time i+0/level B.S B.p)))
    (B.center i) R at hy
  rw [zero_div, add_zero, ← mul_div_cancel₀ R hsq.ne'] at hy
  rw [riemannianBallOf_scaleMetric] at hy
  have e := (ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top _ _ _) ENNReal.ofReal_ne_top).mpr hy
  rw [ENNReal.toReal_ofReal (by positivity)] at e
  exact e.le

end Train

end Infinity
end AncientKRF
