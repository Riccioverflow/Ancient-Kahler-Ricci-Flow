import FullKRF.DistanceProbe
import DifferentialGeometry.Geometry.Comparison.Distance.DistanceSpeed

/-! # Recovery of the Riemannian metric from the distance via initial speeds -/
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
namespace DistanceCharts
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "Iₙ" => (𝓡 n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {H : SmoothRiemannianMetric (𝓡 n) N}
  [ConnectedSpace M] [ConnectedSpace N] [NeZero n]

open DifferentialGeometry.Geometry.Comparison.Distance

omit [ConnectedSpace N] in
theorem speed (hG : RiemannianMetricComplete G) {e : M → N} (hs : ContMDiff Iₙ Iₙ ∞ e)
    (h : ∀ x y, riemannianEDistOf H (e x) (e y) = riemannianEDistOf G x y)
    (x : M) (v : TangentSpace Iₙ x) :
    H.inner (e x) (mfderiv Iₙ Iₙ e x v) (mfderiv Iₙ Iₙ e x v) = G.inner x v v := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace Iₙ M
  let : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace Iₙ N
  let : T2Space (TangentBundle Iₙ M) := inferInstance
  let : T2Space (TangentBundle Iₙ N) := inferInstance
  let := inducedMetricSpace G
  let : CompleteSpace M := riemannianMetricComplete_iff_inducedMetricSpace.mp hG
  let : RiemannianBundle (fun x : M => TangentSpace Iₙ x) := ⟨G.toRiemannianMetric⟩
  obtain ⟨hi,hE,hc⟩ := inducedMetricSpace_riemannian G
  let γ := intrinsicGeodesic G hE x v
  have hg : MDifferentiableAt Iᵣ Iₙ γ 0 :=
    (intrinsicGeodesic_contMDiff G hE x v).mdifferentiable (by simp) _
  have he : γ 0 = x := intrinsicGeodesic_zero G hE x v
  have hv : (mfderiv Iᵣ Iₙ γ 0 (1:ℝ) : EuclideanSpace ℝ (Fin n)) = v :=
    intrinsicGeodesic_mfderiv_zero G hE x v
  have hp := hs.mdifferentiable (by simp) (γ 0)
  have hl := riemannianEDistOf_div_tendsto_speed H (e ∘ γ) 0 (hp.comp 0 hg)
  have hr := riemannianEDistOf_div_tendsto_speed G γ 0 hg
  simp only [Function.comp_apply,h] at hl
  have ha := congrArg (fun s : ℝ => s ^ 2) (tendsto_nhds_unique hl hr)
  rw [Real.sq_sqrt (metric_inner_self_nonneg _ _ _),Real.sq_sqrt (metric_inner_self_nonneg _ _ _)] at ha
  erw [mfderiv_comp_apply 0 hp hg (1:ℝ),hv] at ha
  exact (congrArg (fun y : M => H.inner (e y) (mfderiv Iₙ Iₙ e y v)
    (mfderiv Iₙ Iₙ e y v) = G.inner y v v) he).mp ha

omit [ConnectedSpace N] in
theorem metric_complete (hG : RiemannianMetricComplete G) {e : M ≃ₘ⟮Iₙ,Iₙ⟯ N}
    (h : ∀ x y, riemannianEDistOf H (e x) (e y) = riemannianEDistOf G x y) :
    pullbackMetricCross H e = G := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [pullbackMetricCross_inner]
  have hh := speed hG e.contMDiff h x (v+w)
  simp only [map_add,add_apply,speed hG e.contMDiff h] at hh
  linarith only [hh,G.symm x v w,H.symm (e x) (mfderiv Iₙ Iₙ e x v) (mfderiv Iₙ Iₙ e x w)]

omit [ConnectedSpace N] [SigmaCompactSpace M] in
theorem metric [CompactSpace M] {e : M ≃ₘ⟮Iₙ,Iₙ⟯ N}
    (h : ∀ x y, riemannianEDistOf H (e x) (e y) = riemannianEDistOf G x y) :
    pullbackMetricCross H e = G :=
  metric_complete (.of_compact _) h

end DistanceCharts

end Paper
end AncientKRF
end
