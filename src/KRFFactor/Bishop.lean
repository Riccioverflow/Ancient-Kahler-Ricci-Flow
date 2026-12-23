import KRFFactor.Volume
import KRFAdvanced.Ricci
import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio

/-! # Factor estimates from product noncollapse and Bishop comparison -/

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.VectorField

namespace AncientKRF.Factor
set_option maxHeartbeats 1600000

variable {E F H K M X : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X] [T2Space X] [SigmaCompactSpace X]

open scoped ENNReal
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.BonnetMyers

/-- Volume of the Euclidean unit ball, as a real number. -/
def unitVol (n : ℕ) : ℝ := (Volume.euclideanUnitBallVolume n).toReal

theorem unitVol_pos (n : ℕ) : 0 < unitVol n :=
  ENNReal.toReal_pos (Volume.euclideanUnitBallVolume_pos n).ne'
    (Volume.euclideanUnitBallVolume_ne_top n)

variable [I.Boundaryless] [J.Boundaryless]

theorem bishop [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]
    [T2Space (TangentBundle I M)] (g : SmoothRiemannianMetric I M)
    (hc : RiemannianMetricComplete g) (hric : RicciBoundedBelow g 0)
    (p : M) {r : ℝ} (hr : 0 < r) :
    vol g p r ≤ ENNReal.ofReal (unitVol (Module.finrank ℝ E) * r^Module.finrank ℝ E) := by
  rw [ENNReal.ofReal_mul (unitVol_pos _).le,unitVol,
    ENNReal.ofReal_toReal (Volume.euclideanUnitBallVolume_ne_top _)]
  exact (Volume.riemannianBallOf_volume_bishop_nonnegative g hc hric p).2 r hr

omit [SigmaCompactSpace M] in
theorem ricci_lower [CompleteSpace E] [BoundarylessManifold I M]
    {g : SmoothRiemannianMetric I M} {A : TangentJ I M}
    (hk : IsKahler g A) (hb : ∀ x, BKAt g A x) : RicciBoundedBelow g 0 := by
  intro x v
  rw [zero_mul,← metricRicciAt_apply_eq_ricciTensor]
  exact ricci_nonneg hk x (hb x) v

variable [NeZero (Module.finrank ℝ F)] [ConnectedSpace X] [T2Space (TangentBundle J X)]

/-- Once the second factor is scalar flat, no restriction on the radius is lost. -/
theorem noncollapsed_of_flat_right
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J X)
    (hc : RiemannianMetricComplete h) (hric : RicciBoundedBelow h 0)
    (hs : ∀ y, metricScalarAt h y = 0)
    {κ : ℝ} (nc : SliceNoncollapsed (g.prod h) κ) :
    SliceNoncollapsed g (κ / unitVol (Module.finrank ℝ F)) := by
  let q := Classical.arbitrary X
  refine ⟨div_pos nc.1 (unitVol_pos _),fun p r hr hR => ?_⟩
  refine cancel_factor nc.1 (unitVol_pos _) hr (product_lower g h nc p q hr ?_)
    (bishop h hc hric q hr)
  intro x hx y _
  rw [hs,add_zero]
  exact hR x hx

/-- Before flatness, both factors have a uniform lower bound at every radius
permitted by the scalar bound on the product. -/
theorem factor_bounds [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]
    [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J X)
    (hc : RiemannianMetricComplete g) (hd : RiemannianMetricComplete h)
    (hg : RicciBoundedBelow g 0) (hh : RicciBoundedBelow h 0)
    {κ r : ℝ} (nc : SliceNoncollapsed (g.prod h) κ) (p : M) (q : X) (hr : 0 < r)
    (hs : ∀ x ∈ riemannianBallOf g p r, ∀ y ∈ riemannianBallOf h q r,
      metricScalarAt g x + metricScalarAt h y ≤ 1 / r^2) :
    ENNReal.ofReal (κ / unitVol (Module.finrank ℝ F)) *
        (ENNReal.ofReal r) ^ Module.finrank ℝ E ≤ vol g p r ∧
      ENNReal.ofReal (κ / unitVol (Module.finrank ℝ E)) *
        (ENNReal.ofReal r) ^ Module.finrank ℝ F ≤ vol h q r := by
  have hl := product_lower g h nc p q hr hs
  refine ⟨cancel_factor nc.1 (unitVol_pos _) hr hl (bishop h hd hh q hr),?_⟩
  rw [Nat.add_comm,mul_comm (vol g p r)] at hl
  exact cancel_factor nc.1 (unitVol_pos _) hr hl (bishop g hc hg p hr)

end AncientKRF.Factor
end
