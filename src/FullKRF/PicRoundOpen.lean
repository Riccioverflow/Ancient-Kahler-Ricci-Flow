import FullKRF.PicMargin

/-! # Uniform strict pinching on all sufficiently close metrics to a round limit -/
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
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open DifferentialGeometry.Geometry.Metric.Convergence
omit [SigmaCompactSpace M]
variable {H : SmoothRiemannianMetric (𝓡 n) M} {ε k : ℝ}

variable {g : ℕ → SmoothRiemannianMetric (𝓡 n) M} [CompactSpace M]

theorem RoundModel.floor_eventually (h : RoundModel G k)
    (hc : MetricCPConvergenceOn univ 2 g G H) (hs : 0 < s) (hs' : (n:ℝ)*s < 1) :
    ∀ᶠ i in atTop, floor (g i) s := by
  obtain ⟨c,h₁,h₂⟩ := exists_between (show s * ((n:ℝ)/2) < 1/2 by linarith)
  have hcpos : 0 < c := lt_of_le_of_lt (by positivity) h₁
  let ε := c/s - (n:ℝ)/2
  have hε : 0 < ε := sub_pos.mpr ((lt_div_iff₀ hs).mpr (by linarith))
  have hu := Metric.tendstoUniformlyOn_iff.mp (hc.tendstoUniformlyOn_metricScalarAt
    isCompact_univ) ε hε
  filter_upwards [hu,strict_lower_of_limit hc (fun y v => h.einstein y v v) hcpos.le h₂]
    with i hi hbound
  intro x v
  apply le_trans _ (hbound x v)
  apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg (g i) x v)
  have hu' := hi x (mem_univ x)
  rw [Real.dist_eq,h.scalar] at hu'
  unfold ε at hu'
  rw [mul_comm]
  exact (le_div_iff₀ hs).mp (by linarith [abs_lt.mp hu'])

theorem RoundModel.strict_eventually (h : RoundModel G k)
    (hc : MetricCPConvergenceOn univ 2 g G H) (hd : 0 < n) (hs : 0 < s) :
    ∀ᶠ i in atTop, Strict (g i) s := by
  obtain ⟨ε,hε,hsmall,hm⟩ := h.exists_margin hd s
  obtain ⟨N,hN⟩ := (hc.change_reference isCompact_univ G) ε hε
  have hu := Metric.tendstoUniformlyOn_iff.mp (hc.tendstoUniformlyOn_metricScalarAt
    isCompact_univ) ε hε
  filter_upwards [hu,eventually_ge_atTop N] with i hi hi'
  intro x u v hv
  have hj : JetClose (g i) G x ε := ⟨hε,hsmall,fun j hj =>
    (CovariantDerivative.derivNorm_le_sup isCompact_univ hj (g i) G G
      (mem_univ x)).trans (hN i hi').le⟩
  refine hm.trans_le (hj.margin_le h hs ?_ hv)
  have hh := hi x (mem_univ x)
  rw [Real.dist_eq,h.scalar] at hh
  linarith only [abs_lt.mp hh]

end Deform

end Isotropic

end Paper
end AncientKRF
end
