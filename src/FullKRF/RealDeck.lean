import FullKRF.RealGeometry
import KRFCover.Growth

/-! # Real Ricci flow and finite sets of covering transformations
The packing argument of KRFCover.Growth needs only Ricci nonnegativity,
a scalar decay bound, and noncollapse downstairs.
-/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold Topology ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF.RealDeck
open Cover
open Factor
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]
  [Inhabited M] [SecondCountableTopology M]
open Harnack.Height Reduced
open DifferentialGeometry.Geometry.Metric.SolutionBasic

variable [CompleteSpace E]
  {F : AncientFlow I M} [BoundarylessManifold I M] {κ K : ℝ}


theorem control_lifted (h : RealControl F) : RealControl F.lifted := by
  constructor
  · intro t ht x v
    rw [metricRicciAt_apply_eq_ricciTensor]
    have he := ricciTensor_lifted_natural (F.S.metric t) x v v
      (Connection.chartRiemannBasisIdentity_LeviCivita (liftedMetric (F.S.metric t)) x)
      (Connection.chartRiemannBasisIdentity_LeviCivita (F.S.metric t) (proj x))
    exact (h.nonneg t ht (proj x) v).trans_eq
      ((metricRicciAt_apply_eq_ricciTensor _ _ _ _).trans he.symm)
  obtain ⟨C,hC,hb⟩ := h.bounded
  exact ⟨C,hC,fun t ht x => (cover_rmNorm (F.S.metric t) x).trans_le (hb t ht (proj x))⟩

theorem displacement (h : RealControl F) (hd : 2 ≤ Module.finrank ℝ E)
    (k : Propagation.Cap F K) (hk : 0 < K)
    (x : UniversalCover M) {r : ℝ} (hr : 0 < r)
    (a : FundamentalGroup M (default : M)) (ha : radius F.lifted.S x 0 (a • x) < r) :
    a • x ∈ riemannianBallOf (liftedMetric (F.S.metric (-(K*r)^2))) x
      ((1 + distortion (Module.finrank ℝ E) K * K) * r) := by
  have hh := RealReduced.additive_growth (control_lifted h) (cap_lifted k) hk hd (le_refl 0)
    (sq_pos_of_pos (mul_pos hk hr)) x (a • x)
  rw [zero_sub,Real.sqrt_sq (mul_pos hk hr).le] at hh
  rw [Comparison.Volume.mem_riemannianBallOf_iff_toReal_riemannianEDistOf_lt]
  refine hh.trans_lt ?_
  linarith only [ha]

theorem card_bound (h : RealControl F) (nc : F.Noncollapsed κ) (hd : 2 ≤ Module.finrank ℝ E)
    (k : Propagation.Cap F K) (hk : 0 < K)
    (s : Finset (FundamentalGroup M (default : M))) :
    (s.card : ℝ) * κ ≤ unitVol (Module.finrank ℝ E) *
      (2 + distortion (Module.finrank ℝ E) K * K) ^ Module.finrank ℝ E := by
  let n := Module.finrank ℝ E
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : IsManifold I 1 (UniversalCover M) :=
    IsManifold.of_le (I := I) (n := ∞) (by decide)
  let : T2Space (TangentBundle I (UniversalCover M)) := inferInstance
  let x : UniversalCover M := basePoint
  let d (a : FundamentalGroup M (default : M)) := radius F.lifted.S x 0 (a • x)
  obtain ⟨C,hC⟩ := (s.finite_toSet.image d).bddAbove
  let r := max C 0 + 1
  have hr : 0 < r := by unfold r; positivity
  have hu (a) (ha : a ∈ s) : d a < r :=
    (hC (mem_image_of_mem d ha)).trans_lt
      ((le_max_left C 0).trans_lt (lt_add_of_pos_right _ zero_lt_one))
  let D := distortion n K
  have hD : 0 < D := distortion_pos _ hk
  let t := -(K*r)^2
  have ht : t ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
  let R := (1+D*K)*r
  have hR : 0 < R := by unfold R; positivity
  have hp := packing (F.S.metric t) x s hR.le hr.le
    (fun a ha => RealDeck.displacement h hd k hk x hr a (hu a ha))
  have hlow := (nc t ht).2 (proj x) r hr (fun y _ => scalar_at_scale k hr y)
  have hl := control_lifted h
  have hupper := bishop (F.lifted.S.metric t) (F.lifted.complete t ht)
    (by
      intro z v
      rw [zero_mul,← metricRicciAt_apply_eq_ricciTensor]
      exact hl.nonneg _ ht z v) x (add_pos hR hr)
  have H := (mul_le_mul_right hlow (s.card : ℝ≥0∞)).trans (hp.trans hupper)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (nc t ht).1.le,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (mul_nonneg (unitVol_pos _).le (by positivity))] at hreal
  rw [show R+r = (2+D*K)*r by unfold R; ring,mul_pow,← mul_assoc,← mul_assoc] at hreal
  exact le_of_mul_le_mul_right hreal (pow_pos hr _)

end AncientKRF.RealDeck
end
