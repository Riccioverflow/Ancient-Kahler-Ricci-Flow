import FullKRF.PicSign
import FullKRF.PicScale

/-! # A strict failure persists backwards under isometric transport -/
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

open Harnack.Local
open Orthogonal (WindowData)
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
variable {a : ℝ} {o : M} {W : ℝ → M → ℝ} {U : Set M} {k : ℝ → ℝ}

theorem previous_bad (h : WindowData F.S a b o W U)
    (hk : Continuous k) (hb : b < 0) (ht : t ∈ Icc a b) (hw : 0 < W t x)
    (hz : bil (gₜ) u u = 0)
    (hn : test (gₜ) (4 / W t x) (k t) u v < 0) :
    ∃ s ∈ Icc a b, Bad F W k U s ∧ s < t := by
  obtain ⟨ha,hx⟩ := h.inside t ht x hw
  have ht' := ht.2.trans_lt hb
  obtain ⟨z,w,hu,hv,hzz,hh⟩ := negative_unit hz hn
  obtain ⟨P⟩ := F.past_gauge
  have hW : ContinuousAt (fun s => W s x) t :=
    (h.cont t ht' x).comp (f := fun s => (s,x)) (continuous_id.prodMk continuous_const).continuousAt
  let p := fun s => -value (metricRm04 (F.S.metric s) x) (travel P t s z) (travel P t s w) +
    4 / W s x * ‖bil (gₜ) z w‖^2 + k s * (mag (gₜ) z * mag (gₜ) w)
  have hc : ContinuousAt p t := ((value_time P ht' z w).continuousAt.neg.add
    ((continuousAt_const.div hW hw.ne').mul continuousAt_const)).add
      (hk.continuousAt.mul continuousAt_const)
  have hn' : p t < 0 := by
    simpa only [p,travel_self,value_rm,neg_neg] using (show
      sec (gₜ) z w + 4 / W t x * ‖bil (gₜ) z w‖^2 + k t * (mag (gₜ) z * mag (gₜ) w) < 0 from hh)
  have h₁ : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
  have h₂ : ∀ᶠ s in 𝓝[<] t, a < s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)
  obtain ⟨s,hs,hs',hp,hg⟩ := (h₁.and (h₂.and
    ((hW.continuousWithinAt.tendsto.eventually (lt_mem_nhds hw)).and
      (hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds hn'))))).exists
  have hs₀ := (hs.trans ht').le
  refine ⟨s,⟨hs'.le,hs.le.trans ht.2⟩,⟨x,hx,travel P t s z,travel P t s w,
    (travel_mag P ht'.le hs₀ z).trans hu,(travel_mag P ht'.le hs₀ w).trans hv,
    (travel_bil P ht'.le hs₀ z z).trans hzz,(gauge_lt hp ?_).le⟩,hs⟩
  rw [test,travel_mag P ht'.le hs₀,travel_mag P ht'.le hs₀,travel_bil P ht'.le hs₀]
  simpa only [p,value_rm,neg_neg] using hg

end Isotropic

end Paper
end AncientKRF
end
