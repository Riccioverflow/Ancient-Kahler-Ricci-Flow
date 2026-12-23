import FullKRF.Tensors
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.MapDistance

/-! # The basepoint comparison places each fixed point in the controlled balls -/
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

variable [T2Space (TangentBundle (𝓡 n) M)]
variable {B : Blowups J κ}
namespace Extract
variable (c : Extract B) [NeZero n] [ConnectedSpace M]

theorem lands (x : c.P.M) :
    ∀ᶠ i in atTop, c.map i x ∈ riemannianClosedBallOf
      ((B.flow (c.index i)).S.metric 0) (B.point (c.index i)) (c.index i) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : ConnectedSpace c.P.M := c.connected
  let : IsManifold (𝓡 n) 1 c.P.M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace c.P.M := Manifold.metrizableSpace (𝓡 n) c.P.M
  let : T3Space c.P.M := inferInstance
  let g := c.S.metric 0
  let p := c.P.basepoint
  let ρ := (riemannianEDistOf g p x).toReal
  have hρ : 0 ≤ ρ := ENNReal.toReal_nonneg
  have hcomp : RiemannianMetricComplete g := by unfold g; rw [c.zero]; exact ⟨c.complete⟩
  let K := riemannianClosedBallOf g p (3*ρ+1)
  have hk : IsCompact K := hcomp.closedEBall_isCompact _ _
  obtain ⟨G,hG,he⟩ := c.metrics (le_refl 0)
  let H := fun i => (B.flow (c.index i)).S.metric 0
  have hd := MetricCPConvergenceOn.eventually_uniform_edist_toReal_of_pullback
    (M := fun _ => M) H c.chart p hρ (show 3*ρ < 3*ρ+1 by linarith) hk (hG K hk 0)
    (c.sources hk) (by
      filter_upwards [he K hk] with i hi y hy v
      obtain ⟨U,hU,_,heq⟩ := hi
      exact heq y (hU hy) v v) (show (0:ℝ) < 1 from zero_lt_one)
  have hp : p ∈ riemannianClosedBallOf g p ρ := by
    change riemannianEDistOf g p p ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  have hx : x ∈ riemannianClosedBallOf g p ρ := by
    change riemannianEDistOf g p x ≤ ENNReal.ofReal (riemannianEDistOf g p x).toReal
    rw [ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)]
  have hl : Tendsto (fun i => (c.index i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp c.increasing.tendsto_atTop
  filter_upwards [hd,hl.eventually (eventually_ge_atTop (ρ+1))] with i hi hlarge
  have hh := (abs_lt.mp (hi p hp x hx)).2
  change (riemannianEDistOf (H i) (c.map i c.P.basepoint) (c.map i x)).toReal - ρ < 1 at hh
  rw [c.center] at hh
  change riemannianEDistOf (H i) (B.point (c.index i)) (c.map i x) ≤ ENNReal.ofReal (c.index i)
  change ρ + 1 ≤ (c.index i:ℝ) at hlarge
  have hu := ENNReal.ofReal_le_ofReal
    (show (riemannianEDistOf (H i) (B.point (c.index i)) (c.map i x)).toReal ≤ (c.index i:ℝ)
      by linarith)
  rwa [ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)] at hu

theorem upper (ht : t ≤ 0) (x : c.P.M) : c.S.scalar t x ≤ 4 := by
  apply le_of_tendsto (c.scalar_converges ht x)
  have hl : Tendsto (fun i => (c.index i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp c.increasing.tendsto_atTop
  filter_upwards [c.lands x,hl.eventually (eventually_ge_atTop (-t))] with i hi hti
  exact B.upper _ _ ⟨by change -t ≤ (c.index i:ℝ) at hti; linarith,ht⟩ _ hi

end Extract

end Paper
end AncientKRF
end
