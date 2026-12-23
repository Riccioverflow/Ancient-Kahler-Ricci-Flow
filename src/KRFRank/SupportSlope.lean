import KRFRank.ConeBound

/-! # First variation of the maximum on a moving fiber at a normal tensor -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


open Asymptotics
namespace HorizontalSet
omit [BoundarylessManifold I M] [CompleteSpace E]
variable [CompactSpace M] [ConnectedSpace M]

theorem support_flat (h : HorizontalSet g S)
    (hB : ∀ u v : TangentSpace I x, metricNabla0S g B x (vec3 v u u) = 0) :
    (fun y => fiberSupport S B y - fiberSupport S B x) =o[𝓝 x]
      (fun y => extChartAt I x y - extChartAt I x x) := by
  rw [isLittleO_iff]
  intro ε hε
  let β := Classical.arbitrary (SmoothBumpFunction I x)
  let a := extChartAt I x
  let W := {z | z ∈ a.source ∧ (β =ᶠ[𝓝 z] 1) ∧
      ∀ u : TangentSpace I z, (⟨z,u⟩ : TM) ∈ S →
        ∀ w : E, |chartFunctional g B x ⟨z,u⟩ w| ≤ ε/2/2 * ‖w‖}
  have hW : W ∈ 𝓝 x := inter_mem (extChartAt_source_mem_nhds x)
    (inter_mem (eventually_eventually_nhds.mpr β.eventuallyEq_one)
      (h.small_derivatives hB (half_pos (half_pos hε))))
  obtain ⟨d,hd,hc⟩ := chartCost_near β hW
  obtain ⟨R,hR,hR'⟩ := h.bound B
  let C := (2*R+1)/d
  have hC : 0 < C := by unfold C; positivity
  have hCd : 2*R+1 ≤ C*d := (div_mul_cancel₀ _ hd.ne').ge
  have ha : ContinuousAt a x := continuousAt_extChartAt x
  have ht : ContinuousAt (fun y => ‖a y - a x‖) x := (ha.sub continuousAt_const).norm
  have hk : ∀ᶠ y in 𝓝 x, C * ‖a y - a x‖ < ε/2 :=
    ((continuousAt_const.mul ht).eventually (Iio_mem_nhds (by simpa using half_pos hε)))
  have hr : ∀ᶠ y in 𝓝 x, ε * ‖a y - a x‖ < 1 :=
    ((continuousAt_const.mul ht).eventually (Iio_mem_nhds (by simp)))
  obtain ⟨u,hu,he⟩ := h.support_attained B x
  filter_upwards [hW,ha.eventually hc,hk,hr] with y hy hy' hyc hyr
  obtain ⟨v,hv,he'⟩ := h.support_attained B y
  have ht' : C * ‖a y - a x‖^2 + ε/2 * ‖a y - a x‖ ≤ ε * ‖a y - a x‖ := by
    linarith [mul_le_mul_of_nonneg_right hyc.le (norm_nonneg (a y - a x))]
  have h₁ := h.support_compare hC (half_pos hε) hCd hR' (mem_extChartAt_source x)
    hv hy.2.1.self_of_nhds (ht'.trans hyr.le) hc.self_of_nhds
  have h₂ := h.support_compare hC (half_pos hε) hCd hR' hy.1
    hu β.eq_one (by change C * ‖a x - a y‖^2 + ε/2 * ‖a x - a y‖ ≤ 1
                    rw [norm_sub_rev]; exact ht'.trans hyr.le) hy'
  dsimp only at h₁ h₂
  rw [he'] at h₁
  rw [he,norm_sub_rev] at h₂
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by linarith only [h₂.trans ht'],h₁.trans ht'⟩

theorem support_curve (h : HorizontalSet g S) {γ : ℝ → M} {s : ℝ}
    (hγ : MDifferentiableAt Iᵣ I γ s)
    (hB : ∀ u v : TangentSpace I (γ s), metricNabla0S g B (γ s) (vec3 v u u) = 0) :
    HasDerivAt (fun t => fiberSupport S B (γ t)) 0 s := by
  let a := extChartAt I (γ s)
  have hd : DifferentiableAt ℝ (a ∘ γ) s :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((mdifferentiableAt_extChartAt (mem_chart_source H (γ s))).comp s hγ)
  rw [hasDerivAt_iff_isLittleO]
  simp only [smul_zero,sub_zero]
  exact ((h.support_flat hB).comp_tendsto hγ.continuousAt).trans_isBigO hd.isBigO_sub

end HorizontalSet

end AncientKRF.TwoPlanes
end
