import KRFPropagation.Modulus

/-! # Extracting reduced potentials on the same pointed metric limit -/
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

omit [NeZero n] [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)] in
/-- The regularized flow is based at its normalized time zero, corresponding
to −1 in the original blow-down coordinates. -/
theorem anchor_metric (B : Train F J κ) (i : ℕ) :
    (B.term i).metric 0 = slice F 0 (B.pos i) := by
  change (F.dilate (B.pos i)).metric 0 = _
  rw [F.dilate_metric,slice,zero_sub,mul_neg_one,zero_sub]

def pulled (c : Seed B) (p : M) (i : ℕ) (x : (space c).M) : ℝ :=
  redLength F.S 0 p (c.compactness.maps.map i x) (B.T (c.compactness.subseq i))

/-- The compactness maps may be defined arbitrarily away from their
sources. All continuity estimates are made on a fixed compact region
once the comparison maps contain that region. -/
theorem extract_potential (c : Seed B) (p : M) (hp : ∀ i, B.p i = p)
    {ι : ℕ → ℕ} (hι : StrictMono ι) :
    ∃ (ψ : ℕ → ℕ) (f : C((space c).M,ℝ)), StrictMono ψ ∧
      ∀ A : Set (space c).M, IsCompact A →
        TendstoUniformlyOn (fun i => pulled c p (ι (ψ i))) f atTop A := by
  let P := space c
  let q := P.basepoint
  let σ := c.compactness.subseq
  let Φ := c.compactness.maps
  let : ConnectedSpace P.M := c.targetConn
  let : TopologicalSpace.MetrizableSpace P.M := Manifold.metrizableSpace (𝓡 n) P.M
  let : PseudoMetricSpace P.M := P.metric.toPseudoMetricSpace
  let : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) P.M
  let ρ := fun (i : ℕ) (x y : P.M) =>
    (riemannianEDistOf (slice F 0 (B.pos (σ i))) (Φ.map i x) (Φ.map i y)).toReal
  let good := fun (R : ℝ) (i : ℕ) =>
    ∀ x ∈ Metric.closedBall q R, ∀ y ∈ Metric.closedBall q R, ρ i x y ≤ 2*dist x y
  have eventual (R : ℝ) (hr : 0 ≤ R) : ∀ᶠ i in atTop, good R i := by
    have hg := Φ.eventually_edist_map_le_on_closed_ball c.compactness.convergence.metrics
      c.toCanonicalMetricCompactness.reference_eq_limit c.compactness.limit_complete
      q hr (by norm_num : (1:ℝ) < 2)
    filter_upwards [hg] with i hi
    have hball (x : P.M) (hx : x ∈ Metric.closedBall q R) :
        x ∈ riemannianClosedBallOf P.metric q R := by
      change edist q x ≤ ENNReal.ofReal R
      rw [edist_dist,ENNReal.ofReal_le_ofReal_iff hr,dist_comm]
      exact hx
    intro x hx y hy
    have hd := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (riemannianEDistOf_ne_top P.metric x y)) (hi.2 x (hball x hx) y (hball y hy))
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2)] at hd
    unfold ρ
    rw [← anchor_metric B (σ i)]
    exact hd
  obtain ⟨K,_,k⟩ := Propagation.cap_of_decay B.sol.typeI_bound
  have hb (R : ℝ) (hr : 0 ≤ R) (i : ℕ) (hi : good R i)
      (x : P.M) (hx : x ∈ Metric.closedBall q R) :
      |pulled c p i x| ≤ K^2+R^2 := by
    have hd := hi q (Metric.mem_closedBall_self hr) x hx
    have he : ρ i q x ≤ 2*R := by
      rw [dist_comm] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left (show dist x q ≤ R from hx) (by norm_num))
    have hu := normalized_upper B.sol k le_rfl (B.pos (σ i)) p (Φ.map i x)
    have hn := (div_nonneg (sq_nonneg _) (by have := B.pos (σ i); positivity)).trans
      (distance_lower B.sol le_rfl (B.pos (σ i)) p (Φ.map i x))
    have hs := pow_le_pow_left₀ (show 0 ≤ ρ i q x from ENNReal.toReal_nonneg) he 2
    unfold ρ at hs
    rw [show Φ.map i q = B.p (σ i) from Φ.basepoint_map i,hp] at hs
    change |redLength F.S 0 p (Φ.map i x) (B.T (σ i))| ≤ _
    rw [abs_of_nonneg hn]
    linarith only [hu,hs]
  have uniform (R : ℝ) (hr : 0 ≤ R) (ε : ℝ) (hε : 0 < ε) :
      ∃ d > (0:ℝ), ∀ i, good R i → ∀ x ∈ Metric.closedBall q R, ∀ y ∈ Metric.closedBall q R,
        dist x y < d → dist (pulled c p i x) (pulled c p i y) < ε := by
    obtain ⟨η,hη,hmod⟩ := modulus B.sol k (K^2+R^2) hε
    refine ⟨η/2,half_pos hη,?_⟩
    intro i hi x hx y hy hxy
    apply hmod 0 le_rfl _ (B.pos (σ i)) p (Φ.map i x) (Φ.map i y)
      ((le_abs_self _).trans (hb R hr i hi x hx)) ((le_abs_self _).trans (hb R hr i hi y hy))
    exact (hi x hx y hy).trans (by linarith only [hxy])
  apply exhaust_ascoli q (fun i => pulled c p (ι i))
  · intro R hr
    filter_upwards [hι.tendsto_atTop.eventually (eventual R hr)] with i hi
    intro x hx
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨d,hd,hg⟩ := uniform R hr ε hε
    exact ⟨d,hd,fun y hy hdist => hg (ι i) hi y hy x hx hdist⟩
  · intro x
    refine ⟨K^2+(dist x q)^2,?_⟩
    filter_upwards [hι.tendsto_atTop.eventually (eventual (dist x q) dist_nonneg)] with i hi
    exact hb _ dist_nonneg (ι i) hi x (Metric.mem_closedBall.mpr le_rfl)
  · intro R hr ε hε
    obtain ⟨d,hd,hg⟩ := uniform R hr.le ε hε
    exact ⟨d,hd,hι.tendsto_atTop.eventually ((eventual R hr.le).mono (fun i hi => hg i hi))⟩

end Backward
end AncientKRF
