import FullKRF.WindowEndpoint

/-! # Uniform convergence of the pulled-back metric on every compact space-time cylinder -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : WindowSequence.{u} n κ}

namespace WindowExtraction
variable (c : WindowExtraction B)

def Pulls (G : ℕ → ℝ → SmoothRiemannianMetric (𝓡 n) c.P.M) : Prop :=
  ∀ K : Set c.P.M, IsCompact K → ∀ᶠ i in atTop,
    ∃ U : Set c.P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ (c.chart i).source ∧
      ∀ t : ℝ, ∀ x ∈ U, ∀ v w, (G i t).inner x v w = c.pulled t i x v w

theorem compact_time {G : ℕ → ℝ → SmoothRiemannianMetric (𝓡 n) c.P.M}
    (hG : c.Pulls G) (b : ℝ) (K : Set c.P.M) (hK : IsCompact K)
    (p : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc b 0,
      metricDerivNormSupOn K p (G i t) (c.S.metric t) c.P.metric < ε := by
  obtain ⟨k,hsub,hk⟩ := c.exhaust b K hK
  let : SigmaCompactSpace (c.V k) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 n) (c.V k).isOpen)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T := Set.range (fun x : K => (⟨x,hsub x.property⟩ : c.V k))
  have hT : IsCompact T := isCompact_range
    (continuous_subtype_val.subtype_mk (fun x : K => hsub x.property))
  have him : Subtype.val '' T = K := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact y.property
    · exact fun hx => ⟨_,⟨⟨x,hx⟩,rfl⟩,rfl⟩
  obtain ⟨j,hj⟩ := c.tends k T hT p ε hε
  filter_upwards [eventually_ge_atTop j,hG K hK] with i hi he t ht
  obtain ⟨U,hU,hKU,_,heq⟩ := he
  obtain ⟨hsrc,hc⟩ := hj i hi
  have hh : metricDerivNormSupOn T p (c.localMetric k i hsrc t)
      ((c.S.metric t).restrictOpen (c.V k)) (c.P.metric.restrictOpen (c.V k)) < ε :=
    hc t ⟨hk.trans ht.1,ht.2⟩
  have hcongr := supOn_congr_left T p ((G i t).restrictOpen (c.V k))
    (c.localMetric k i hsrc t) ((c.S.metric t).restrictOpen (c.V k))
    (c.P.metric.restrictOpen (c.V k)) (by
      intro x hx a _
      apply DerivativeNorm.metricDerivNorm_eq_of_metric_eventuallyEq
      have hxU := hKU (show (x : c.P.M) ∈ K by rw [← him]; exact mem_image_of_mem _ hx)
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (x := x) (hU.mem_nhds hxU)] with z hz
      intro v w
      rw [c.local_inner]
      exact heq t z hz v w)
  rw [← hcongr,DerivativeNorm.Restriction.metricDerivNormSupOn_restrictOpen,him] at hh
  exact hh

theorem compact_point {G : ℕ → ℝ → SmoothRiemannianMetric (𝓡 n) c.P.M}
    (hG : c.Pulls G) (b : ℝ) (x : c.P.M) (p : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc b 0, ∀ a ≤ p,
      metricDerivNorm a (G i t) (c.S.metric t) c.P.metric x < ε := by
  filter_upwards [c.compact_time hG b {x} isCompact_singleton p ε hε] with i hi t ht a ha
  exact lt_of_le_of_lt (CovariantDerivative.derivNorm_le_sup (I := 𝓡 n) isCompact_singleton ha
    (G i t) (c.S.metric t) c.P.metric (x := x) (mem_singleton x)) (hi t ht)

end WindowExtraction

end Paper
end AncientKRF
end
