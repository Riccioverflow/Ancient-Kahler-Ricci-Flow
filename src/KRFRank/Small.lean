import KRFRank.Transfer
import KRFRank.ScaledRicci
import KRFPropagation.Extract
import KRFSplitting.Distribution

/-! # Transporting entire Ricci-null subspaces into expanding balls -/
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

/-- A subspace of at least the prescribed dimension on which the scaled
Ricci form is strictly less than a times the metric, away from zero. -/
def SmallSpace (F : AncientFlow (𝓡 n) M) (y : M) (T a : ℝ) (m : ℕ) : Prop :=
  ∃ S : Submodule ℝ (TangentSpace (𝓡 n) y), m ≤ Module.finrank ℝ S ∧
    ∀ v ∈ S, v ≠ 0 → T * ricciTensor (F.S.metric (-T)) y v v <
      a * (F.S.metric (-T)).inner y v v

omit [NeZero n] [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)] in
theorem small_vector {y : M} {T a : ℝ} (ht : 0 < T) (v : TangentSpace (𝓡 n) y) :
    ricciTensor ((F.dilate ht).metric 0) y v v <
        a * ((F.dilate ht).metric 0).inner y v v ↔
      T * ricciTensor (F.S.metric (-T)) y v v < a * (F.S.metric (-T)).inner y v v := by
  rw [F.dilate_metric,zero_sub,mul_neg_one,scaleMetric_inner,ricciTensor_scaleMetric,
    mul_left_comm a T⁻¹,lt_inv_mul_iff₀ ht]

theorem small_limit_ball (c : Seed B) {m : ℕ}
    (hd : ∀ x, ricciRank (space c).metric x + m ≤ n) (R : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, ∀ y : M,
      (riemannianEDistOf ((B.term (c.compactness.subseq i)).metric 0)
        (B.p (c.compactness.subseq i)) y).toReal ≤ R →
      SmallSpace F y (B.T (c.compactness.subseq i)) a m := by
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
  have conv : ∀ A : Set (space c).M, IsCompact A →
      metricSourceConvergesOn Φ (CanonicalMetricCompactness.canonicalSourceData Φ) A 2 := by
    intro A hA
    have eq : c.compactness.convergence.metrics.domain =
        CanonicalMetricCompactness.canonicalSourceData Φ :=
      funext c.toCanonicalMetricCompactness.domain_eq_canonical
    rw [← eq]
    exact c.compactness.convergence.metrics.converges A hA 2
  filter_upwards [he,Transfer.null_transfer conv hk ha] with i hi hi' y hy
  have hm : y ∈ riemannianBallOf ((B.term (σ i)).metric 0) (Φ.map i q) r := by
    rw [show Φ.map i q = B.p (σ i) from Φ.basepoint_map i]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr
      (hy.trans_lt (lt_add_one _))
  obtain ⟨x,hx,rfl⟩ := hi.2 hm
  let D : PartialDiffeomorph (𝓡 n) (𝓡 n) (space c).M M ∞ := Φ.partialDiffeomorph i
  have hD := PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ D (x := x) (hi.1 hx)
  let L : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) (D x) :=
    (hD.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  let S := (ricciSharp (space c).metric x).ker
  have hr : ricciRank (space c).metric x + Module.finrank ℝ S =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
    (ricciSharp (space c).metric x).toLinearMap.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace_fin] at hr
  refine ⟨S.map L.toLinearMap,?_,?_⟩
  · refine le_trans (b := Module.finrank ℝ S) ?_ (L.finrank_map_eq S).ge
    have := hd x
    omega
  rintro _ ⟨v,hv,rfl⟩ hw
  have hz : ricciTensor (space c).metric x v v = 0 := by
    have h0 : ricciTensor (space c).metric x v = 0 :=
      (ricciSharp_null (space c).metric x v).mp hv
    rw [h0]
    rfl
  have hv' : v ≠ 0 := by rintro rfl; exact hw (map_zero _)
  apply (small_vector (B.pos (σ i)) _).mp
  exact hi' x hx v hv' hz

end Backward
end AncientKRF
end
