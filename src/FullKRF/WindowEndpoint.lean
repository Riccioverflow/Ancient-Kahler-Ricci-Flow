import FullKRF.WindowComplex
import FullKRF.WindowVolume
import FullKRF.Uniform
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.CoefficientEvolution

/-! # The extracted limit is a complete Kähler κ-solution including time zero -/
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

theorem monotone_metric (ht : t ≤ 0) (x : c.P.M) (v : TangentSpace (𝓡 n) x) :
    (c.S.metric 0).inner x v v ≤ (c.S.metric t).inner x v v := by
  let : IsManifold (𝓡 n) 1 c.P.M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  have h := DifferentialGeometry.RicciFlow.Estimates.metric_inner_antitoneOn_of_ricci_nonnegative_interior c.S c.solves
    (a := t) (b := 0) (fun _ hr => hr.2) (fun _ hr => hr.2)
    (by
      intro r hr y w
      exact ricci_nonneg (c.kahler hr.2.le) y (c.bk hr.2.le y) w) x v
  exact h ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht

theorem complete_slice (ht : t ≤ 0) : RiemannianMetricComplete (c.S.metric t) := by
  have hc : RiemannianMetricComplete (c.S.metric 0) := by
    rw [c.zero]
    exact ⟨c.complete⟩
  exact hc.of_lower zero_lt_one (fun x v => by rw [one_mul]; exact c.monotone_metric ht x v)

/-- Joint smoothness includes the terminal metric of the limit. -/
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

def ancient : AncientFlow (𝓡 n) c.P.M where
  S := c.S
  complete _ ht := c.complete_slice ht
  smooth := c.smooth_closed
  equation _ ht x v w :=
    DifferentialGeometry.RicciFlow.Evolution.Metric.ancient_metric_hasDerivWithinAt
      c.S c.solves rfl rfl ht x v w

theorem data [NeZero n] (hn : B.Noncollapsing) : KahlerData c.ancient c.complex κ :=
  ⟨fun _ ht => c.kahler ht,fun _ ht => c.bk ht,
    fun _ ht => c.noncollapse_of_complete hn ht (c.complete_slice ht)⟩

theorem solution [NeZero n] (hn : B.Noncollapsing) : c.ancient.KappaSolution c.complex κ := by
  let : ConnectedSpace c.P.M := c.connected
  exact (c.data hn).solution

end WindowExtraction

end Paper
end AncientKRF
end
