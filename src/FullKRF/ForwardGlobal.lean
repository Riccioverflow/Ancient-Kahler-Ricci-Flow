import FullKRF.ForwardCharts
import KRFRank.Marked
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedRegularity

/-! # Global comparisons and smooth terminal data for a compact limit -/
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

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

namespace Forward

variable [T2Space (TangentBundle (𝓡 n) M)] {B : Samples n M}
namespace Extract
variable (c : Extract B)

theorem compact_of_diameter [CompactSpace M] [Nonempty M] {R : ℝ} (hr : 0 < R)
    (hd : ∀ i, ∀ x : M,
      x ∈ riemannianClosedBallOf ((B.flow i).S.metric 0) (B.point i) R) :
    CompactSpace c.P.M := by
  let : ConnectedSpace c.P.M := c.connected
  obtain ⟨i,hi⟩ := (c.targets R hr).exists
  let d : PartialDiffeomorph (𝓡 n) (𝓡 n) M c.P.M ∞ := (c.maps.partialDiffeomorph i).symm
  obtain ⟨e,_⟩ := Backward.onto_compact d (fun x _ => hi (hd (c.f i) x))
  exact e.toHomeomorph.compactSpace

theorem diffeos [ConnectedSpace M] (h : CompactSpace c.P.M) :
    ∀ᶠ i in atTop, ∃ e : c.P.M ≃ₘ⟮𝓡 n,𝓡 n⟯ M, ⇑e = c.map i := by
  let : Nonempty c.P.M := ⟨c.P.basepoint⟩
  filter_upwards [c.sources isCompact_univ] with i hi
  exact Backward.onto_compact (c.chart i) hi

theorem smooth_global [ConnectedSpace M] (h : CompactSpace c.P.M) (ht : t ≤ 0) :
    ∃ g : ℕ → SmoothRiemannianMetric (𝓡 n) c.P.M,
      (∀ k, MetricCPConvergenceOn univ k g (c.S.metric t) (c.S.metric t)) ∧
        ∀ᶠ i in atTop, ∃ e : c.P.M ≃ₘ⟮𝓡 n,𝓡 n⟯ M,
          g i = pullbackMetricCross ((B.flow (c.index i)).S.metric t) e := by
  obtain ⟨g,hg,hinner⟩ := c.metrics ht
  refine ⟨g,hg univ isCompact_univ,?_⟩
  filter_upwards [hinner univ isCompact_univ,c.diffeos h] with i hi hd
  obtain ⟨e,he⟩ := hd
  obtain ⟨U,hU,_,hg'⟩ := hi
  refine ⟨e,?_⟩
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [pullbackMetricCross_inner,he]
  exact hg' x (hU (mem_univ x)) v w

theorem smooth_closed : JointSmooth c.S (Iic 0) := by
  intro p hp
  have ht : p.1 ≤ 0 := hp.1
  have h := solution_metricCLMSection_contMDiffOn_closed c.S c.solves
    (a := p.1-2) (c := p.1-1) (b := 0) (by linarith) (by linarith)
    (fun _ h => h.2) (fun _ h => h.2)
  apply (h p ⟨⟨by linarith,ht⟩,trivial⟩).mono_of_mem_nhdsWithin
  have hu : {q : ℝ × c.P.M | p.1-1 < q.1} ∈ 𝓝 p :=
    continuousAt_fst (Ioi_mem_nhds (show p.1-1 < p.1 by linarith))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hu] with q hq hq'
  exact ⟨⟨le_of_lt hq',hq.1⟩,trivial⟩

def ancient (hc : CompactSpace c.P.M) : AncientFlow (𝓡 n) c.P.M where
  S := c.S
  complete _ _ := RiemannianMetricComplete.of_compact _
  smooth := c.smooth_closed
  equation _ ht x v w :=
    DifferentialGeometry.RicciFlow.Evolution.Metric.ancient_metric_hasDerivWithinAt
      c.S c.solves rfl rfl ht x v w


end Extract
end Forward

end Paper
end AncientKRF
end
