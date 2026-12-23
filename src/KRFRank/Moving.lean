import KRFRank.Diameter
import KRFRank.Shift
import KRFPropagation.Extract

/-! # Compactness of pointed limits with moving centers -/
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

open Harnack.Height

variable [CompactSpace M]

omit [T2Space (TangentBundle (𝓡 n) M)] [NeZero n] in
theorem compact_diameter (h : F.KappaSolution J κ)
    (hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ A : ℝ, ∀ {T : ℝ} (ht : 0 < T), 1 ≤ T → ∀ x y : M,
      (riemannianEDistOf (slice F 0 ht) x y).toReal ≤ A := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨K,hK,k⟩ := Propagation.cap_of_decay h.typeI
  obtain ⟨R,hR,hb⟩ := exists_uniform_riemannianEDistOf_bound_of_compact_preconnected
    (F.S.metric 0) (ContinuousMap.id M) p
  let D := distortion (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) K
  refine ⟨(R+R)+D,?_⟩
  intro T ht hT x y
  have he : Harnack.Height.radius F.S x 0 y ≤ R+R := by
    unfold Harnack.Height.radius
    have hi : riemannianEDistOf (F.S.metric 0) p y ≤ ENNReal.ofReal R := by
      rw [riemannianEDistOf_comm]
      exact hb y
    have hh := (riemannianEDistOf_triangle (F.S.metric 0) x p y).trans (add_le_add (hb x) hi)
    rw [← ENNReal.ofReal_add hR hR] at hh
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hs : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt hT
  rw [slice_radius,div_le_iff₀ (by positivity), add_mul]
  exact (additive_growth h k hK hd le_rfl ht x y).trans
    (add_le_add (he.trans (le_mul_of_one_le_right (by positivity) hs)) le_rfl)

theorem compact_moving_limit (c : Seed B) (hd : 2 ≤ n) : CompactSpace (space c).M := by
  obtain ⟨A,ha⟩ := compact_diameter B.sol (by simpa using hd)
  let q := (space c).basepoint
  let σ := c.compactness.subseq
  let Φ := c.compactness.maps
  let r := A + 1
  let K := riemannianClosedBallOf (space c).metric q (2*r+1)
  have hc : RiemannianMetricComplete (space c).metric := ⟨c.compactness.limit_complete⟩
  have hk : IsCompact K := hc.closedEBall_isCompact q _
  have he := Φ.eventually_ball_subset_image_closed_ball c.compactness.convergence.metrics
    c.toCanonicalMetricCompactness.reference_eq_limit c.compactness.limit_complete
    q (by norm_num : (1:ℝ) < 2) (lt_add_one (2*r))
  have all : K = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨N,hN⟩ := (maps c).source_subset (K := {x}) isCompact_singleton
    obtain ⟨i,hi,hit,hin⟩ := (he.and
      (((B.large.comp c.compactness.strictMono.tendsto_atTop).eventually
        (eventually_ge_atTop 1)).and (eventually_ge_atTop N))).exists
    have hm : Φ.map i x ∈ riemannianBallOf ((B.term (σ i)).metric 0) (Φ.map i q) r := by
      rw [anchor_metric]
      apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr
      exact (ha (B.pos (σ i)) hit _ _).trans_lt (lt_add_one _)
    obtain ⟨z,hz,hzx⟩ := hi.2 hm
    let D := Φ.partialDiffeomorph i
    have hz' : z = x := by
      calc
        z = D.symm (Φ.map i z) := (D.left_inv' (hi.1 hz)).symm
        _ = D.symm (Φ.map i x) := congrArg D.symm hzx
        _ = x := D.left_inv' (hN i hin (mem_singleton x))
    exact hz' ▸ hz
  exact isCompact_univ_iff.mp (all ▸ hk)

end Backward
end AncientKRF
end
