import KRFCover.Section
import KRFFactor.Volume
import KRFPast.Inclusive
import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckIsometryGlobal

/-! # Disjoint translates over one downstairs ball -/

noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold Topology ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF.Cover
open Factor
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]
  [Inhabited M] [SecondCountableTopology M]

private local instance : MeasurableSpace (UniversalCover M) := borel (UniversalCover M)
private local instance : BorelSpace (UniversalCover M) := ⟨rfl⟩

/-- The open-set image estimate also bounds the outer measure of any image. -/
theorem image_le (g : SmoothRiemannianMetric I M) (A : Set (UniversalCover M)) :
    riemannianVolumeMeasure I M g (proj '' A) ≤
      riemannianVolumeMeasure I (UniversalCover M) (liftedMetric g) A := by
  let _ := riemannianVolumeMeasure_regular (liftedMetric g)
  rw [A.measure_eq_iInf_isOpen]
  exact le_iInf fun U => le_iInf fun hU => le_iInf fun ho =>
    (measure_mono (image_mono hU)).trans (universalCover_volume_image_le_geometry g U ho)

omit [I.Boundaryless] [SigmaCompactSpace M] [ConnectedSpace M] [SecondCountableTopology M] in
theorem deck_distance (g : SmoothRiemannianMetric I M)
    (a : FundamentalGroup M (default : M)) (x y : UniversalCover M) :
    riemannianEDistOf (liftedMetric g) (a • x) (a • y) =
      riemannianEDistOf (liftedMetric g) x y :=
  (universalCover_deck_isometry_of_liftedMetric g a) x y

/-- A finite family of deck transformations whose displacements are < R
accounts for at least that many copies of the downstairs ball of radius r. -/
theorem packing (g : SmoothRiemannianMetric I M) (x : UniversalCover M)
    (s : Finset (FundamentalGroup M (default : M))) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hd : ∀ a ∈ s, a • x ∈ riemannianBallOf (liftedMetric g) x R) :
    s.card * vol g (proj x) r ≤ vol (liftedMetric g) x (R+r) := by
  classical
  let U := riemannianBallOf (liftedMetric g) x r
  have ho : IsOpen U := isOpen_lt (continuous_riemannianEDist (liftedMetric g) x) continuous_const
  have hπ : IsLocalHomeomorph (proj : UniversalCover M → M) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (proj_isCoveringMap (X := M)).isCoveringMapOn.isLocalHomeomorphOn
  obtain ⟨A,hA,hAU,hinj,himg⟩ := representatives hπ U ho
  let B := fun a : FundamentalGroup M (default : M) => (fun y : UniversalCover M => a • y) '' A
  let μ := riemannianVolumeMeasure I (UniversalCover M) (liftedMetric g)
  have hb (a) : MeasurableSet (B a) :=
    ((deckDiffeo (I := I) a).toHomeomorph.toMeasurableEquiv.measurableSet_image).mpr hA
  have he (a) : vol g (proj x) r ≤ μ (B a) := by
    have eq : proj '' B a = riemannianBallOf g (proj x) r := by
      rw [← image_riemannianBallOf_proj,← himg]
      unfold B
      rw [image_image]
      rfl
    exact (congrArg (riemannianVolumeMeasure I M g) eq.symm).trans_le (image_le g _)
  have hp : PairwiseDisjoint (↑s) B := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,hz'⟩
    change b • z = a • y at hz'
    have hzπ := congrArg proj hz'
    rw [proj_deckAct,proj_deckAct] at hzπ
    have eq : z = y := hinj hz hy hzπ
    subst z
    have hh : (a⁻¹ * b) • y = y := by rw [mul_smul,hz',inv_smul_smul]
    exact hab (inv_mul_eq_one.mp ((deckAct_eq_self_iff y).mp hh))
  have hs : (⋃ a ∈ s, B a) ⊆ riemannianBallOf (liftedMetric g) x (R+r) := by
    intro z hz
    obtain ⟨a,ha,y,hy,rfl⟩ := mem_iUnion₂.mp hz
    change riemannianEDistOf (liftedMetric g) x (a • y) < ENNReal.ofReal (R+r)
    rw [ENNReal.ofReal_add hR hr]
    refine (riemannianEDistOf_triangle _ _ (a • x) _).trans_lt
      (ENNReal.add_lt_add (hd _ ha) ?_)
    rw [deck_distance]
    exact hAU hy
  calc
    _ = ∑ _a ∈ s, vol g (proj x) r := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ s, μ (B a) := Finset.sum_le_sum fun a _ => he a
    _ = μ (⋃ a ∈ s, B a) := (measure_biUnion_finset hp (fun a _ => hb a)).symm
    _ ≤ _ := measure_mono hs

end AncientKRF.Cover
end
