import KRFPropagation.PointDistance

/-! # Confinement of reduced-length sublevels to compact comparison regions -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle


variable [ConnectedSpace M]


open Set

/-- Whole sublevel sets on the approximating manifolds, even where the
comparison maps are only partial, eventually come from a single compact set. -/
theorem capture_levels (c : Seed B) (p : M) (hp : ∀ i, B.p i = p)
    (hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) (a : ℝ) :
    ∃ A : Set (space c).M, IsCompact A ∧
      ∀ᶠ i in atTop, ∀ y, redLength F.S 0 p y (B.T (c.compactness.subseq i)) ≤ a →
        ∃ x ∈ A, c.compactness.maps.map i x = y := by
  obtain ⟨K,hk,k⟩ := Propagation.cap_of_decay B.sol.typeI_bound
  let D := distortion (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) K
  let r := D + Real.sqrt (4*a) + 1
  let q := (space c).basepoint
  let σ := c.compactness.subseq
  let Φ := c.compactness.maps
  have hc : RiemannianMetricComplete (space c).metric := ⟨c.compactness.limit_complete⟩
  refine ⟨riemannianClosedBallOf (space c).metric q (2*r+1),hc.closedEBall_isCompact q _,?_⟩
  have he := Φ.eventually_ball_subset_image_closed_ball c.compactness.convergence.metrics
    c.toCanonicalMetricCompactness.reference_eq_limit c.compactness.limit_complete
    q (by norm_num : (1:ℝ) < 2) (lt_add_one (2*r))
  filter_upwards [he] with i hi
  intro y hy
  apply hi.2
  change riemannianEDistOf ((B.term (σ i)).metric 0) (Φ.map i q) y < ENNReal.ofReal r
  rw [anchor_metric,show Φ.map i q = B.p (σ i) from Φ.basepoint_map i,hp]
  apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr
  let d := (riemannianEDistOf (slice F 0 (B.pos (σ i))) p y).toReal
  have hu : (max 0 (d-D))^2/4 ≤ a :=
    (normalized_lower B.sol k hk hdim le_rfl (B.pos (σ i)) p y).trans hy
  have hh := Real.sqrt_le_sqrt (show (max 0 (d-D))^2 ≤ 4*a by linarith only [hu])
  rw [Real.sqrt_sq (le_max_left _ _)] at hh
  change d < D + Real.sqrt (4*a) + 1
  linarith only [(le_max_right _ _).trans hh]

/-- No minimizing curves or marked minimizing points on the approximating
slices are assumed. The infimum is taken over the entire original manifold. -/
theorem infimum_limit (c : Seed B) (p : M) (hp : ∀ i, B.p i = p)
    (hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (f : C((space c).M,ℝ))
    (hf : ∀ A : Set (space c).M, IsCompact A →
      TendstoUniformlyOn (fun i => pulled c p (ψ i)) f atTop A)
    (x : (space c).M) (hx : ∀ y, f x ≤ f y) :
    Tendsto (fun i => ⨅ y, redLength F.S 0 p y (B.T (c.compactness.subseq (ψ i))))
      atTop (𝓝 (f x)) := by
  let σ := c.compactness.subseq
  let Φ := c.compactness.maps
  let g := fun i y => redLength F.S 0 p y (B.T (σ (ψ i)))
  obtain ⟨K,hk,k⟩ := Propagation.cap_of_decay B.sol.typeI_bound
  have hb (i : ℕ) : BddBelow (range (g i)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨y,rfl⟩
    exact (div_nonneg (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 4)).trans
      (normalized_lower B.sol k hk hdim le_rfl (B.pos (σ (ψ i))) p y)
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb'
    obtain ⟨d,hbd,hdf⟩ := exists_between hb'
    obtain ⟨A,hA,hcap⟩ := capture_levels c p hp hdim d
    have he := Metric.tendstoUniformlyOn_iff.mp (hf A hA) (f x-d) (sub_pos.mpr hdf)
    filter_upwards [hψ.tendsto_atTop.eventually hcap,he] with i hi hu
    refine lt_of_lt_of_le hbd (le_ciInf (fun y => ?_))
    by_contra! hy
    obtain ⟨z,hz,rfl⟩ := hi y hy.le
    have hu' := hu z hz
    rw [Real.dist_eq,abs_lt] at hu'
    change pulled c p (ψ i) z < d at hy
    linarith only [hu'.1,hu'.2,hx z,hy]
  · intro b hb'
    have hx' := (hf {x} isCompact_singleton).tendsto_at (mem_singleton x)
    filter_upwards [hx'.eventually (Iio_mem_nhds hb')] with i hi
    exact (ciInf_le (hb i) (Φ.map (ψ i) x)).trans_lt hi

end Backward
end AncientKRF
