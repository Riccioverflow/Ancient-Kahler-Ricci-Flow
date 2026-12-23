import FullKRF.ForwardRicciLimit
import FullKRF.ForwardSharpening
import FullKRF.PicEinstein
import FullKRF.WholeLimit

/-! # Einstein rigidity and compactness of the terminal blow-up limit -/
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
variable [T2Space (TangentBundle (𝓡 n) M)]
variable {B : Samples n M}
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Compactness.Fields

open Isotropic Isotropic.Deform
open DifferentialGeometry.Geometry.Comparison.BonnetMyers

namespace Extract
variable (c : Extract B)
local notation "Iₙ" => (𝓡 n)
local notation "g₀" => c.S.metric 0

theorem nonneg (h : Sharpening B) (x : c.P.M) : RealPropagation.RicNonneg (g₀) x := by
  intro v
  rw [metricRicciAt_apply_eq_ricciTensor]
  refine ge_of_tendsto (c.ricci_converges le_rfl x v) (.of_forall fun i => ?_)
  have hr := h.nonneg (c.index i) (c.map i x) (mfderiv Iₙ Iₙ (c.map i) x v)
  rw [metricRicciAt_apply_eq_ricciTensor] at hr
  exact hr

theorem sharp_floor (h : Sharpening B) : floor (g₀) (1/n) := by
  intro x v
  let R := metricScalarAt (g₀) x
  rcases (c.nonneg h x).scalar.eq_or_lt with he|hp
  · rw [← he,mul_zero,zero_mul,← metricRicciAt_apply_eq_ricciTensor]
    exact c.nonneg h x v
  have hl : Tendsto (fun b : ℝ => b * R * (g₀).inner x v v)
      (𝓝[<] (1 / (n:ℝ))) (𝓝 ((1 / (n:ℝ)) * R * (g₀).inner x v v)) :=
    (show Continuous (fun b : ℝ => b * R * (g₀).inner x v v) by fun_prop).continuousWithinAt
  refine le_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hr := c.scalar_converges (le_refl 0) x
  have hg := c.pull_converges (le_refl 0) x v v
  refine le_of_tendsto_of_tendsto ((hr.const_mul b).mul hg)
    (c.ricci_converges le_rfl x v) ?_
  filter_upwards [c.increasing.tendsto_atTop.eventually
    (h.improved b hb (R/2) (half_pos hp)),hr.eventually (Ioi_mem_nhds (half_lt_self hp))]
    with i hi hm
  exact hi _ (le_of_lt hm) (mfderiv Iₙ Iₙ (c.map i) x v)

theorem scalar_one (h : Sharpening B) (hd : 3 ≤ n) (x : c.P.M) :
    metricScalarAt (g₀) x = 1 := by
  let : NeZero n := ⟨by omega⟩
  let : ConnectedSpace c.P.M := c.connected
  obtain ⟨R,hR⟩ := (c.sharp_floor h).constant (c.nonneg h) (by omega)
  rw [hR,← hR c.P.basepoint]
  exact tendsto_nhds_unique_of_eventuallyEq (c.scalar_converges le_rfl c.P.basepoint)
    tendsto_const_nhds (.of_forall fun i => by simp only [c.center,h.center])

theorem compact_limit (h : Sharpening B) (hd : 3 ≤ n) : CompactSpace c.P.M := by
  let : ConnectedSpace c.P.M := c.connected
  let : IsManifold Iₙ 1 c.P.M :=
    IsManifold.of_le (I := Iₙ) (n := ∞) (by decide)
  have hn : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by omega⟩
  have hd' : 0 < (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (show 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) from hn))
  have ha : 0 < 1 / (n:ℝ) := div_pos zero_lt_one (by exact_mod_cast (show 0 < n by omega))
  have hc : RiemannianMetricComplete (g₀) := by rw [c.zero]; exact ⟨c.complete⟩
  apply bonnet_myers_compactSpace_of_complete_metric (g₀) hc hn (div_pos ha hd')
  rw [mul_div_cancel₀ _ hd'.ne']
  intro x v
  have hh := c.sharp_floor h x v
  rwa [c.scalar_one h hd,mul_one] at hh

end Extract
end Forward

end Paper
end AncientKRF
end
