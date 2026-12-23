import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.PeriodicComparison
import FullKRF.PicReal
import FullKRF.PicMotion

/-! # A left time derivative on the moving isotropic cone -/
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

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Analysis.Parabolic
local notation "gₜ" => F.S.metric t

theorem value_time (P : PastGauge F.S) (ht : t < 0) (u v : Cx) :
    HasDerivAt (fun s => value (metricRm04 (F.S.metric s) x)
      (travel P t s u) (travel P t s v))
      (value (roughLap0SField (gₜ) (metricRm04 (gₜ)) x) u v -
        2 * value (curvatureQuadraticCombination (gₜ) (metricRm04 (gₜ)) x) u v) t := by
  have D := tensor_move (x := x) P ht
  simp only [value_real,combine,travel]
  have hh := (((D u.1 v.1 u.1 v.1).sub (D u.2 v.2 u.1 v.1)).sub
    ((D u.1 v.1 u.2 v.2).sub (D u.2 v.2 u.2 v.2))).add
    (((D u.1 v.2 u.1 v.2).add (D u.2 v.1 u.1 v.2)).add
      ((D u.1 v.2 u.2 v.1).add (D u.2 v.1 u.2 v.1)))
  refine hh.congr_deriv ?_
  ring

theorem time_bound {l k : ℝ → ℝ} {r c : ℝ} (ht : t < 0)
    (hl : HasDerivAt l r t) (hk : HasDerivAt k c t)
    (hz : bil (gₜ) u u = 0)
    (hm : test (gₜ) (l t) (k t) u v = 0)
    (hp : ∀ᶠ s in 𝓝[<] t, Good (F.S.metric s) x (l s) (k s)) :
    2 * value (curvatureQuadraticCombination (gₜ) (metricRm04 (gₜ)) x) u v +
      c * (mag (gₜ) u * mag (gₜ) v) + r * ‖bil (gₜ) u v‖^2 ≤
        value (roughLap0SField (gₜ) (metricRm04 (gₜ)) x) u v := by
  obtain ⟨P⟩ := F.past_gauge
  have hx := ((value_time P ht u v).neg.add (hl.mul_const (‖bil (gₜ) u v‖^2))).add
    (hk.mul_const (mag (gₜ) u * mag (gₜ) v))
  have h := deriv_nonpos_of_eventually_le_left hx.differentiableAt (by
    filter_upwards [hp,self_mem_nhdsWithin] with s hs hs'
    have hst := (show s < t from hs').le.trans ht.le
    have H := hs (travel P t s u) (travel P t s v)
      ((travel_bil P ht.le hst u u).trans hz)
    unfold test at hm H
    rw [travel_bil P ht.le hst,travel_mag P ht.le hst,travel_mag P ht.le hst] at H
    simp only [Pi.add_apply,Pi.neg_apply,travel_self,value_rm,neg_neg,hm]
    exact H)
  rw [hx.deriv] at h
  linarith only [h]

end Isotropic

end Paper
end AncientKRF
end
