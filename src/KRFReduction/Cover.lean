import KRFReduction.Compact
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.UniversalCover
import DifferentialGeometry.Geometry.Comparison.Volume.UniversalCoverNoncollapse

/-!
# Lifting the structures in Definitions 2.1(ii) and 3.1

The universal-cover charts identify the differential of the projection
with the identity on the model. On every sheet the pullback theorem
therefore applies to the same lifted J. The ball condition downstairs
is obtained from the scalar test upstairs by surjectivity on the ball.
-/
noncomputable section
open Bundle Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Analysis.TimeInterval
namespace AncientKRF
set_option maxHeartbeats 1300000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

def coverJ (J : TangentJ I M) : TangentJ I (UniversalCover M) := fun x => J (proj x)

omit [FiniteDimensional ℝ E] in
theorem coverJ_intertwines (J : TangentJ I M) (x : UniversalCover M) (v : TangentSpace I x) :
    mfderiv I I proj x (coverJ J x v) = J (proj x) (mfderiv I I proj x v) := by
  rw [(proj_hasMFDerivAt_id (I := I) x).mfderiv]
  rfl

variable [I.Boundaryless] [T2Space M]

theorem IsKahler.cover_parallel (h : IsKahler g J) (x : UniversalCover M) :
    Parallel.ParallelAt (liftedMetric g) (coverJ J) x := by
  have hd := proj_localDiffeo (I := I) (M := M)
  obtain ⟨D,hx,he⟩ := hd x
  have hinj : InjOn (proj : UniversalCover M → M) D.source := by
    intro y hy z hz heq
    apply D.injOn hy hz
    exact (he hy).symm.trans (heq.trans (he hz))
  obtain ⟨P,hP,_,hp⟩ := DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn
    D.open_source (hd.isLocalDiffeomorphOn D.source) hinj
  refine Parallel.parallel_pullback (D := P) D.open_source hP.ge ?_ h ?_ hx
  · intro y _ v w
    rw [hp,(proj_hasMFDerivAt_id (I := I) y).mfderiv]
    rfl
  · intro y _ v
    rw [hp]
    exact coverJ_intertwines J y v

theorem IsKahler.universalCover (h : IsKahler g J) :
    IsKahler (liftedMetric g) (coverJ J) where
  square x v := h.square (proj x) v
  orthogonal x v w := h.orthogonal (proj x) v w
  smooth Y hY x := (h.cover_parallel x Y (Eventually.of_forall hY)).1
  parallel Y hY x := (h.cover_parallel x Y (Eventually.of_forall hY)).2

theorem BKAt.universalCover {x : UniversalCover M} (h : BKAt g J (proj x)) :
    BKAt (liftedMetric g) (coverJ J) x := by
  have he : paperRm (liftedMetric g) x = paperRm g (proj x) := by
    funext u v w z
    exact congrArg Neg.neg (metricRm_lifted g x u v w z)
  unfold BKAt
  rw [he]
  exact h

variable [CompleteSpace E]

theorem cover_rmNorm (g : SmoothRiemannianMetric I M) (x : UniversalCover M) :
    rmNorm (liftedMetric g) x = rmNorm g (proj x) :=
  congrArg Real.sqrt (normSq0S_metricRm04At_liftedMetric g x)

variable [SigmaCompactSpace M] [ConnectedSpace M] [SecondCountableTopology M] {κ : ℝ}

/-- The scalar-ball version preserves the constant without rescaling. -/
theorem SliceNoncollapsed.universalCover (hn : SliceNoncollapsed g κ) :
    SliceNoncollapsed (liftedMetric g) κ := by
  refine ⟨hn.1,?_⟩
  intro x r hr hcurv
  have himage := image_riemannianBallOf_proj g x r
  have hbase : ∀ y ∈ riemannianBallOf g (proj x) r, metricScalarAt g y ≤ 1 / r^2 := by
    intro y hy
    rw [← himage] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    rw [← metricScalarAt_lifted g z]
    exact hcurv z hz
  have ho : IsOpen (riemannianBallOf (liftedMetric g) x r) :=
    isOpen_lt (continuous_riemannianEDist (liftedMetric g) x) continuous_const
  have hv := universalCover_volume_image_le_geometry g _ ho
  rw [himage] at hv
  exact (hn.2 (proj x) r hr hbase).trans hv

end AncientKRF
