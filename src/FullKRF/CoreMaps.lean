import FullKRF.CoreAnchor
import FullKRF.CoverScale

/-! # Transport of bounded sets in both directions along the pointed comparison maps -/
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
namespace Paper
open RealBackward
namespace Soul
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ}

open RealReduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle


open Set
variable {p : M} {W R : ℝ}

set_option backward.isDefEq.respectTransparency false

def ballAt (F : AncientFlow (𝓡 n) M) (p : M) {T : ℝ} (ht : 0 < T) (r : ℝ) :=
  riemannianBallOf (Reduced.slice F 0 ht) p r

abbrev region (c : Seed B) (p : M) (r : ℝ) (i : ℕ) :=
  ballAt F p (B.pos (index c i)) r

def chart (c : Seed B) (i : ℕ) : PartialDiffeomorph (𝓡 n) (𝓡 n) (space c).M M ∞ :=
  (maps c).partialDiffeomorph (diag c i)

theorem chart_domain (c : Seed B) {K : Set (space c).M} (hk : IsCompact K) :
    ∀ᶠ i in atTop, K ⊆ (chart c i).source := by
  obtain ⟨N,hN⟩ := (maps c).source_subset hk
  exact (eventually_ge_atTop N).mono fun i hi => hN _ (hi.trans ((diag_mono c).id_le i))

theorem chart_inverse (c : Seed B) (hp : ∀ i, B.p i = p) (hr : 0 < R) :
    ∃ K : Set (space c).M, IsCompact K ∧ ∀ᶠ i in atTop,
      ContinuousOn (chart c i).symm (region c p R i) ∧
      MapsTo (chart c i).symm (region c p R i) K ∧
      Set.LeftInvOn (chart c i) (chart c i).symm (region c p R i) := by
  obtain ⟨K,hK,_,he⟩ := compare_covers c hr
  refine ⟨K,hK,?_⟩
  filter_upwards [he,chart_domain c hK] with i hi hd
  rw [hp] at hi
  have hm : region c p R i ⊆ (chart c i) '' K := hi
  have ht : region c p R i ⊆ (chart c i).target := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := hm hx
    exact (chart c i).toPartialEquiv.map_source (hd hz)
  refine ⟨(chart c i).symm.contMDiffOn.continuousOn.mono ht,?_,
    fun _ hx => (chart c i).right_inv (ht hx)⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := hm hx
  exact (congrArg (fun w => w ∈ K) ((chart c i).left_inv (hd hz))).mpr hz

theorem chart_radius (c : Seed B) (hp : ∀ i, B.p i = p) (hw : 0 ≤ W) :
    ∀ᶠ i in atTop, MapsTo (chart c i)
      (riemannianClosedBallOf (space c).metric (space c).basepoint W)
      (region c p (2*W+1) i) := by
  let : ConnectedSpace (space c).M := c.targetConn
  let : PseudoMetricSpace (space c).M := anchorMetric c
  filter_upwards [anchor_control c W hw] with i hi
  intro z hz
  have hm : z ∈ Metric.closedBall (space c).basepoint W := by
    change edist (space c).basepoint z ≤ ENNReal.ofReal W at hz
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff hw,dist_comm] at hz
    exact hz
  have hb := anchor_radius c p hp hw hi z hm
  let : ConnectedSpace M := c.sourceConn
  exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top
    (Reduced.slice F 0 (B.pos (index c i))) p (compare c i z))).mpr
    (hb.trans_lt (lt_add_one _))

theorem chart_compact (c : Seed B) (hp : ∀ i, B.p i = p)
    {K : Set (space c).M} (hk : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ i in atTop,
      ContinuousOn (chart c i) K ∧ MapsTo (chart c i) K (region c p D i) := by
  let : ConnectedSpace (space c).M := c.targetConn
  let : PseudoMetricSpace (space c).M := anchorMetric c
  obtain ⟨r,hr⟩ := hk.isBounded.subset_closedBall (space c).basepoint
  let W := max r 0
  have hw : 0 ≤ W := le_max_right _ _
  refine ⟨2*W+1,by positivity,?_⟩
  filter_upwards [chart_domain c hk,chart_radius c hp hw] with i hd hb
  refine ⟨(chart c i).contMDiffOn.continuousOn.mono hd,?_⟩
  intro x hx
  apply hb
  change edist (space c).basepoint x ≤ ENNReal.ofReal W
  rw [edist_dist,ENNReal.ofReal_le_ofReal_iff hw,dist_comm]
  exact (show dist x (space c).basepoint ≤ r from hr hx).trans (le_max_left _ _)

end Soul

end Paper
end AncientKRF
end
