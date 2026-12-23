import KRFInfinity.Selection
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
omit [BoundarylessManifold I M] in
theorem Selection.nearby (B : Selection S p) (h : EternalKappaSolution S J κ)
    (peak : ScalarPeak S p) (s R : ℝ) {b : ℝ} (hb : level S p < b) :
    ∀ᶠ i in atTop, ∀ y, radius S (B.center i) (B.time i) y ≤ R →
      S.scalar (B.time i + s) y < b := by
  obtain ⟨a,ha⟩ := tail_upper peak hb
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (a - s)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp |s| * a + R))]
      with i hi hj
  intro y hy
  apply ha _ (by linarith [B.late i]) y
  have ht : radius S p (B.time i) (B.center i) ≤
      radius S p (B.time i) y + radius S (B.center i) (B.time i) y := by
    unfold radius
    rw [riemannianEDistOf_comm _ (B.center i) y]
    exact riemannianEDistOf_toReal_triangle _ _ _ _
      (riemannianEDistOf_ne_top _ _ _) (riemannianEDistOf_ne_top _ _ _)
  have hu := radius_compare h peak p y (B.time i) (B.time i + s)
  rw [show B.time i - (B.time i + s) = -s by ring, abs_neg] at hu
  apply le_of_mul_le_mul_left _ (Real.exp_pos |s|)
  linarith [B.far i]

end Infinity
end AncientKRF
