import FullKRF.RealFinite
import FullKRF.CountFiber
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.UniversalCover.Distance

/-! # Loops in a uniformly bounded ball in the rescaled solution -/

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



theorem joined_fiber [Finite (FundamentalGroup M (default : M))]
    (h : RealControl F) (hd : 2 ≤ Module.finrank ℝ E)
    (k : Propagation.Cap F K) (hk : 0 < K) (x : UniversalCover M)
    {T : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hu : Tendsto T atTop atTop) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop,
      Exhaustion.JoinedFiber (proj : UniversalCover M → M) (proj x)
        (riemannianBallOf (slice F 0 (ht i)) (proj x) A) := by
  let D := distortion (Module.finrank ℝ E) K
  have hD : 0 < D := distortion_pos _ hk
  let d (a : FundamentalGroup M (default : M)) := radius F.lifted.S x 0 (a • x)
  obtain ⟨C,hC⟩ := (Set.finite_range d).bddAbove
  refine ⟨1+D,by positivity,?_⟩
  filter_upwards [hu.eventually (eventually_gt_atTop (C ^ 2))] with i hi
  have hc : C < Real.sqrt (T i) := by
    have hg := Real.sqrt_lt_sqrt (sq_nonneg C) hi
    rw [Real.sqrt_sq_eq_abs] at hg
    exact (le_abs_self _).trans_lt hg
  let g := slice F 0 (ht i)
  have hall (y : UniversalCover M) (hy : proj y = proj x) :
      y ∈ riemannianBallOf (liftedMetric g) x (1+D) := by
    obtain ⟨a,rfl⟩ := (proj_eq_iff_smul x y).mp hy.symm
    have hn : radius F.lifted.S x 0 (a • x) < Real.sqrt (T i) :=
      (hC (mem_range_self a)).trans_lt hc
    have hr := RealReduced.additive_growth (control_lifted h) (cap_lifted k)
      hk hd le_rfl (ht i) x (a • x)
    have he : liftedMetric g = slice F.lifted 0 (ht i) := by
      apply SmoothRiemannianMetric.ext_inner
      intro z v w
      rfl
    rw [he,Comparison.Volume.mem_riemannianBallOf_iff_toReal_riemannianEDistOf_lt,
      slice_radius,div_lt_iff₀ (Real.sqrt_pos.mpr (ht i)),add_mul,one_mul]
    exact hr.trans_lt (add_lt_add_left hn _)
  intro b y hb hy
  obtain ⟨γ,hγ⟩ := (isPathConnected_riemannianBallOf (liftedMetric g) x
    (show 0 < 1 + D by positivity)).joinedIn b (hall _ hb) y (hall _ hy)
  refine ⟨γ,fun t => ?_⟩
  rw [← image_riemannianBallOf_proj]
  exact mem_image_of_mem proj (hγ t)

end AncientKRF.RealDeck
end
