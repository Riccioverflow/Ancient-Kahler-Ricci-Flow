import FullKRF.CoverLimit
import FullKRF.CoverRadius
import FullKRF.RealShrink
import FullKRF.OrderBound

/-! # Fundamental group order under a Type-I blow-down at a fixed point -/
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
namespace RealBackward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ}

open RealReduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open Set

open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Topology.Covering DifferentialGeometry.Topology.Covering.UniversalCover
open Exhaustion Paper Factor
set_option backward.isDefEq.respectTransparency false

theorem compare_local (c : Seed B) (K : Set (space c).M) (hk : IsCompact K) :
    ∀ᶠ i in atTop, ContinuousOn (compare c i) K ∧ InjOn (compare c i) K := by
  obtain ⟨N,hN⟩ := (maps c).source_subset hk
  filter_upwards [eventually_ge_atTop N] with i hi
  let d : PartialDiffeomorph (𝓡 n) (𝓡 n) (space c).M M ∞ := (maps c).partialDiffeomorph (diag c i)
  have hs : K ⊆ d.source := hN _ (hi.trans ((diag_mono c).id_le i))
  exact ⟨d.contMDiffOn.continuousOn.mono hs,d.injOn.mono hs⟩

theorem compare_covers (c : Seed B) {A : ℝ} (ha : 0 < A) :
    ∃ K : Set (space c).M, IsCompact K ∧ (space c).basepoint ∈ K ∧
      ∀ᶠ i in atTop, riemannianBallOf (Reduced.slice F 0 (B.pos (index c i)))
        (B.p (index c i)) A ⊆ compare c i '' K := by
  let : ConnectedSpace (space c).M := c.targetConn
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let K := riemannianClosedBallOf (space c).metric (space c).basepoint (3*A)
  have hc : IsCompact K :=
    (show RiemannianMetricComplete (space c).metric from
      ⟨c.compactness.limit_complete⟩).closedEBall_isCompact _ _
  have hx : (space c).basepoint ∈ K := by
    change riemannianEDistOf _ _ _ ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  refine ⟨K,hc,hx,?_⟩
  have hg := c.compactness.maps.eventually_ball_subset_image_of_isCompact_closedBall
    c.compactness.convergence.metrics c.toCanonicalMetricCompactness.reference_eq_limit
    (space c).basepoint (by norm_num : (1:ℝ) < 2) (show 2*A < 3*A by linarith) hc
  filter_upwards [(diag_mono c).tendsto_atTop.eventually hg] with i hi
  rw [← anchor_metric B (index c i),← centered c i]
  exact hi.2

theorem order_mono (c : Seed B) (p : M) (hp : ∀ i, B.p i = p) (hd : 2 ≤ n) :
    Nat.card (FundamentalGroup M p) ≤
      Nat.card (FundamentalGroup (space c).M (space c).basepoint) := by
  let : ConnectedSpace M := c.sourceConn
  let : ConnectedSpace (space c).M := c.targetConn
  let : Inhabited M := ⟨p⟩
  let : Inhabited (space c).M := ⟨(space c).basepoint⟩
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let : LocallyPathConnectedSpace (space c).M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) _
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SemilocallySimplyConnectedSpace (space c).M :=
    manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := secondCountableTopology_of_sigmaCompact (𝓡 n)
  let : Finite (FundamentalGroup M (default : M)) := B.sol.finite_pi_one B.decay p
  obtain ⟨f,hf⟩ := anchor_shrinker c p hp hd
  have hnc : SliceNoncollapsed (space c).metric κ := by
    have h := (full c).nc (-1) (by norm_num)
    change SliceNoncollapsed (metric c (-1+1)) κ at h
    rwa [neg_add_cancel,initial] at h
  let : Finite (FundamentalGroup (space c).M (default : (space c).M)) := hf.finite_pi_one hnc _
  obtain ⟨K,hK,k⟩ := Propagation.cap_of_decay B.decay
  obtain ⟨A,ha,hj⟩ := RealDeck.joined_fiber B.control
    (by rw [finrank_euclideanSpace_fin]; exact hd) k hK basePoint
    (fun i => B.pos (index c i)) (full c).scales
  obtain ⟨D,hc,hx,hcov⟩ := compare_covers c ha
  refine card_limit (n := n) (u := compare c)
    (fun L hl => (compare_local c L hl).mono (fun _ H => H.1))
    (fun i => (centered c i).trans (hp _)) hc hx
    ((compare_local c D hc).mono (fun _ H => H.2)) ?_
  filter_upwards [hj,hcov] with i hi hs
  rw [hp] at hs
  intro x y hx hy
  obtain ⟨γ,hγ⟩ := hi x y hx hy
  exact ⟨γ,fun t => hs (hγ t)⟩

end RealBackward
end AncientKRF
end
