import KRFRank.Small
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scalar

/-! # Transfer of uniform scalar estimates to the entire ball in the original metric -/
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
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set
open DifferentialGeometry.Geometry.Operator
set_option backward.isDefEq.respectTransparency false

theorem scalar_limit_ball (c : Seed B) (a : ℝ)
    (ha : ∀ x, metricScalarAt (space c).metric x = a) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y : M,
      (riemannianEDistOf ((B.term (c.compactness.subseq i)).metric 0)
        (B.p (c.compactness.subseq i)) y).toReal ≤ R →
      |B.T (c.compactness.subseq i) * F.S.scalar (-B.T (c.compactness.subseq i)) y - a| < ε := by
  let q := (space c).basepoint
  let σ := c.compactness.subseq
  let Φ := c.compactness.maps
  let r := R+1
  let K := riemannianClosedBallOf (space c).metric q (2*r+1)
  have hc : RiemannianMetricComplete (space c).metric := ⟨c.compactness.limit_complete⟩
  have hk : IsCompact K := hc.closedEBall_isCompact q _
  have he := Φ.eventually_ball_subset_image_closed_ball c.compactness.convergence.metrics
    c.toCanonicalMetricCompactness.reference_eq_limit c.compactness.limit_complete
    q (by norm_num : (1:ℝ) < 2) (lt_add_one (2*r))
  obtain ⟨N,hN⟩ := pointedScalar_uniform_on_compact_of_canonical_domains
    c.compactness.convergence.metrics c.toCanonicalMetricCompactness.domain_eq_canonical K hk ε hε
  filter_upwards [he,eventually_ge_atTop N] with i hi hi' y hy
  have hm : y ∈ riemannianBallOf ((B.term (σ i)).metric 0) (Φ.map i q) r := by
    rw [show Φ.map i q = B.p (σ i) from Φ.basepoint_map i]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr
      (hy.trans_lt (lt_add_one _))
  obtain ⟨x,hx,rfl⟩ := hi.2 hm
  have h : |(B.term (σ i)).scalar 0 (Φ.map i x) - metricScalarAt (space c).metric x| < ε :=
    (hN i hi').2 x hx
  rw [ha x,Train.term,F.dilate_scalar,zero_sub,mul_neg_one] at h
  exact h

end Backward
end AncientKRF
end
