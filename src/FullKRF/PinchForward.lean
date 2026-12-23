import FullKRF.PinchOpen
import KRFScaleLower.Slab
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.RicciPinching

/-! # Ricci pinching along each compact subinterval in three dimensions -/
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

open DifferentialGeometry.RicciFlow
variable {δ : ℝ}

omit [SigmaCompactSpace M] in
theorem pinched_scale {r : ℝ} (hr : 0 < r) :
    Pinched (scaleMetric r hr G) δ ↔ Pinched G δ := by
  have he (x : M) (v : TangentSpace (𝓡 n) x) :
      δ * metricScalarAt (scaleMetric r hr G) x * (scaleMetric r hr G).inner x v v =
        δ * metricScalarAt G x * G.inner x v v := by
    rw [scalar_scale,scaleMetric_inner]
    field_simp
  simp only [Pinched,he,ricciTensor_scaleMetric]

theorem Pinched.forward [CompactSpace M] (hd : n = 3) (hlt : δ < 1/3)
    (hs : s < t) (ht : t < 0) (h : Pinched (F.S.metric s) δ) :
    Pinched (F.S.metric t) δ := by
  let S := F.zoom s zero_lt_one
  have hsol := F.zoom_closed (t := s) zero_lt_one (show 0 < -s by linarith)
    (by simp)
  have hsm := smoothOfSolution S hsol
  have hx (a : ℝ) : S.metric a = scaleMetric 1 zero_lt_one (F.S.metric (s+a)) := by
    change scaleMetric 1 zero_lt_one (F.S.metric (s+a/1)) = _
    rw [div_one]
  have h0 : Pinched (S.metric 0) δ := by rw [hx,pinched_scale,add_zero]; exact h
  have hdim (x : M) : Module.finrank ℝ (TangentSpace (𝓡 n) x) = 3 :=
    (show Module.finrank ℝ (TangentSpace (𝓡 n) x) = n from finrank_euclideanSpace_fin).trans hd
  have hcar : Icc (0:ℝ) (t-s) ⊆ Icc 0 (-s) := Icc_subset_Icc le_rfl (by linarith)
  have hreg : Ioc (0:ℝ) (t-s) ⊆ Ioo 0 (-s) :=
    fun _ ha => ⟨ha.1,ha.2.trans_lt (by linarith)⟩
  have hp := pinch_solution_closed hsm (sub_nonneg.mpr hs.le) hlt hdim hcar hreg
    (by
      intro x v
      change 0 ≤ metricRicciAt (S.metric 0) x (vec2 v v) -
        δ * metricScalarAt (S.metric 0) x * (S.metric 0).inner x v v
      rw [metricRicciAt_apply_eq_ricciTensor]
      exact sub_nonneg.mpr (h0 x v))
  have h1 : Pinched (S.metric (t-s)) δ := by
    intro x v
    have hv := hp (t-s) (right_mem_Icc.mpr (sub_nonneg.mpr hs.le)) x v
    change 0 ≤ metricRicciAt (S.metric (t-s)) x (vec2 v v) -
      δ * metricScalarAt (S.metric (t-s)) x * (S.metric (t-s)).inner x v v at hv
    rw [metricRicciAt_apply_eq_ricciTensor] at hv
    exact sub_nonneg.mp hv
  rwa [hx,pinched_scale,add_sub_cancel] at h1

end Paper
end AncientKRF
end
