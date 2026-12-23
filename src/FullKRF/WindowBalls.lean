import FullKRF.WindowModel

/-! # Two-sided coverage of balls by the terminal convergence maps -/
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
variable (c : WindowExtraction B) [NeZero n] {a r : ℝ}
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

theorem compact_ball (r : ℝ) :
    IsCompact (riemannianClosedBallOf (c.S.metric 0) c.P.basepoint r) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : ConnectedSpace c.P.M := c.connected
  exact (c.complete_slice le_rfl).closedEBall_isCompact _ _

theorem capture (ha : 0 < a) (hr : a < r) :
    ∀ᶠ i in atTop, riemannianClosedBallOf ((B.S (c.index i)).metric 0) (B.point (c.index i)) a ⊆
      c.map i '' riemannianBallOf (c.S.metric 0) c.P.basepoint r := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : ConnectedSpace c.P.M := c.connected
  let p := c.P.basepoint
  let g := c.S.metric 0
  let ε := (r-a)/a/2
  have he : 0 < ε := by unfold ε; exact half_pos (div_pos (sub_pos.mpr hr) ha)
  have hm : (1+ε)*a < r := by
    unfold ε
    field_simp
    linarith
  let K := riemannianClosedBallOf g p ((1+ε)*(3*a+2))
  have hk : IsCompact K := c.compact_ball _
  filter_upwards [c.close le_rfl K hk (ε/(1+ε)) (by positivity)] with i hi
  let F := c.chart i
  let h := (B.S (c.index i)).metric 0
  have hcmp (x : c.P.M) (hx : x ∈ K) (v : TangentSpace (𝓡 n) x) :=
    quadratic_comparison_of_relative_error (metric_inner_self_nonneg g x v)
      (metric_inner_self_nonneg h (F x) _) he ((hi.2 x hx).2 v)
  have hcap := (inverse_distance_control_on_buffered_metric_ball
    g h F p (by linarith : 1 ≤ 1 + ε) ha.le hk hi.1
    (fun x hx v => (hcmp x hx v).1) (fun x hx v => (hcmp x hx v).2)).1
  intro y hy
  rw [← c.center] at hy
  obtain ⟨ht,hz⟩ := hcap y hy
  exact ⟨F.symm y,hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (ha.trans hr)).mpr hm),F.right_inv ht⟩

theorem forward (ha : 0 < a) (hr : a < r) :
    ∀ᶠ i in atTop, c.map i '' riemannianClosedBallOf (c.S.metric 0) c.P.basepoint a ⊆
      riemannianBallOf ((B.S (c.index i)).metric 0) (B.point (c.index i)) r := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : ConnectedSpace c.P.M := c.connected
  let g := c.S.metric 0
  let p := c.P.basepoint
  let K := riemannianClosedBallOf g p (3*a+1)
  have hk : IsCompact K := c.compact_ball _
  obtain ⟨G,hG,he⟩ := c.metrics (le_refl 0)
  let H := fun i => (B.S (c.index i)).metric 0
  have hd := MetricCPConvergenceOn.eventually_uniform_edist_toReal_of_pullback
    (M := fun i => B.M (c.index i)) H c.chart p ha.le (show 3*a < 3*a+1 by linarith) hk (hG K hk 0)
    (c.sources hk) (by
      filter_upwards [he K hk] with i hi y hy v
      obtain ⟨U,hU,_,heq⟩ := hi
      exact heq y (hU hy) v v) (sub_pos.mpr hr)
  have hp : p ∈ riemannianClosedBallOf g p a := by
    change riemannianEDistOf g p p ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  filter_upwards [hd] with i hi
  rintro _ ⟨x,hx,rfl⟩
  have hh := (abs_lt.mp (hi p hp x hx)).2
  change (riemannianEDistOf (H i) (c.map i c.P.basepoint) (c.map i x)).toReal -
    (riemannianEDistOf g p x).toReal < r-a at hh
  rw [c.center] at hh
  have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  rw [ENNReal.toReal_ofReal ha.le] at hm
  exact (ENNReal.lt_ofReal_iff_toReal_lt
    (riemannianEDistOf_ne_top (H i) (B.point (c.index i)) (c.map i x))).mpr (by linarith)

end WindowExtraction

end Paper
end AncientKRF
end
