import KRFPropagation.Extract

/-! # Convergence of the marked distances on the normalized slices -/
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

def radial (c : Seed B) (x : (space c).M) : ℝ :=
  (riemannianEDistOf (space c).metric (space c).basepoint x).toReal

theorem radial_limit (c : Seed B) (p : M) (hp : ∀ i, B.p i = p)
    (x : (space c).M) :
    Tendsto (fun i => (riemannianEDistOf (slice F 0 (B.pos (c.compactness.subseq i)))
      p (c.compactness.maps.map i x)).toReal) atTop (𝓝 (radial c x)) := by
  let P := space c
  let q := P.basepoint
  let σ := c.compactness.subseq
  let Φ := c.compactness.maps
  let : ConnectedSpace P.M := c.targetConn
  let r := radial c x
  let d := fun i => riemannianEDistOf ((B.term (σ i)).metric 0) (Φ.map i q) (Φ.map i x)
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have hx : x ∈ riemannianClosedBallOf P.metric q r := by
    change riemannianEDistOf P.metric q x ≤ ENNReal.ofReal
      (riemannianEDistOf P.metric q x).toReal
    exact (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top P.metric q x)).ge
  have hsrc := Φ.eventually_edist_map_le_on_closed_ball c.compactness.convergence.metrics
    c.toCanonicalMetricCompactness.reference_eq_limit c.compactness.limit_complete
    q hr (by norm_num : (1:ℝ) < 2)
  have key : Tendsto (fun i => (d i).toReal) atTop (𝓝 r) := by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro t ht
      by_cases ht0 : t < 0
      · exact Eventually.of_forall (fun _ => ht0.trans_le ENNReal.toReal_nonneg)
      obtain ⟨A,hA,hAr⟩ := exists_between ht
      have hA0 := (le_of_not_gt ht0).trans_lt hA
      obtain ⟨R,hR,hRr⟩ := exists_between hAr
      obtain ⟨L,hL,hLR⟩ := exists_between ((one_lt_div hA0).mpr hR)
      have he := Φ.eventually_ball_subset_image_closed_ball c.compactness.convergence.metrics
        c.toCanonicalMetricCompactness.reference_eq_limit c.compactness.limit_complete
        q hL ((lt_div_iff₀ hA0).mp hLR)
      filter_upwards [he,hsrc] with i hi hi'
      apply lt_of_lt_of_le hA
      by_contra! hbad
      have hm : d i < ENNReal.ofReal A :=
        (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr hbad
      obtain ⟨z,hz,hzx⟩ := hi.2 (show Φ.map i x ∈ riemannianBallOf
        ((B.term (σ i)).metric 0) (Φ.map i q) A from hm)
      have hz' : z = x := by
        let D := Φ.partialDiffeomorph i
        calc
          z = D.symm (Φ.map i z) := (D.left_inv' (hi.1 hz)).symm
          _ = D.symm (Φ.map i x) := congrArg D.symm hzx
          _ = x := D.left_inv' (hi'.1 hx)
      subst z
      have hle : r ≤ R := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (show riemannianEDistOf P.metric q x ≤ ENNReal.ofReal R from hz)).trans_eq
          (ENNReal.toReal_ofReal (hA0.trans hR).le)
      exact hRr.not_ge hle
    · intro t ht
      have hc : Continuous (fun L : ℝ => L*r) := continuous_id.mul continuous_const
      have hu : ∀ᶠ L in 𝓝[>] (1:ℝ), L*r < t :=
        ((hc.tendsto 1).eventually (Iio_mem_nhds (by simpa using ht : 1*r < t))).filter_mono
          nhdsWithin_le_nhds
      have hv : ∀ᶠ L in 𝓝[>] (1:ℝ), 1 < L := self_mem_nhdsWithin
      obtain ⟨L,hL,hLt⟩ := (hv.and hu).exists
      have hg := Φ.eventually_image_closed_ball_subset c.compactness.convergence.metrics
        c.toCanonicalMetricCompactness.reference_eq_limit c.compactness.limit_complete q hr hL
      filter_upwards [hg] with i hi
      have hd : d i ≤ ENNReal.ofReal (L*r) := hi.2 ⟨x,hx,rfl⟩
      exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hd).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg (zero_le_one.trans hL.le) hr))).trans_lt hLt
  apply key.congr'
  refine Eventually.of_forall fun i => ?_
  dsimp only [d]
  rw [anchor_metric B (σ i),show Φ.map i q = B.p (σ i) from Φ.basepoint_map i,hp]

end Backward
end AncientKRF
