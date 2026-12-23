import KRFRank.LocalCone
import KRFRank.MixedSlope
import KRFRank.MixedNormal

/-! # Differentiating the support value using a compactly supported extension of the test -/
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

local notation "TP" => TangentPair I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentPair I M)} {m : ℝ}

open Asymptotics
namespace LocalPairs
omit [BoundarylessManifold I M] [CompleteSpace E]




theorem support_flat (h : LocalPairs g S) (hS : SupportedForm B)
    (hB : ∀ u z v : TangentSpace I x, metricNabla0S g B x (vec3 v u z) = 0) :
    (fun y => pairSupport S B y - pairSupport S B x) =o[𝓝 x]
      (fun y => extChartAt I x y - extChartAt I x x) := by
  rw [isLittleO_iff]
  intro ε hε
  let β := Classical.arbitrary (SmoothBumpFunction I x)
  let a := extChartAt I x
  let W := {z | z ∈ a.source ∧ (β =ᶠ[𝓝 z] 1) ∧
      ∀ u t : TangentSpace I z, (⟨z,u,t⟩ : TP) ∈ S →
        ∀ w : E, |mixedFunctional g B x ⟨z,u,t⟩ w| ≤ ε/2/2 * ‖w‖}
  have hW : W ∈ 𝓝 x := inter_mem (extChartAt_source_mem_nhds x)
    (inter_mem (eventually_eventually_nhds.mpr β.eventuallyEq_one)
      (h.small_derivatives hB (half_pos (half_pos hε))))
  obtain ⟨d,hd,hc⟩ := cost_near β hW
  obtain ⟨R,hR,hR'⟩ := h.bound hS
  let C := (2*R+1)/d
  have hC : 0 < C := by unfold C; positivity
  have hCd : 2*R+1 ≤ C*d := (div_mul_cancel₀ _ hd.ne').ge
  have ha : ContinuousAt a x := continuousAt_extChartAt x
  have ht : ContinuousAt (fun y => ‖a y - a x‖) x := (ha.sub continuousAt_const).norm
  have hk : ∀ᶠ y in 𝓝 x, C * ‖a y - a x‖ < ε/2 :=
    ((continuousAt_const.mul ht).eventually (Iio_mem_nhds (by simpa using half_pos hε)))
  have hr : ∀ᶠ y in 𝓝 x, ε * ‖a y - a x‖ < 1 :=
    ((continuousAt_const.mul ht).eventually (Iio_mem_nhds (by simp)))
  obtain ⟨u,p,hu,he⟩ := h.support_attained B x
  filter_upwards [hW,ha.eventually hc,hk,hr] with y hy hy' hyc hyr
  obtain ⟨v,q,hv,he'⟩ := h.support_attained B y
  have ht' : C * ‖a y - a x‖^2 + ε/2 * ‖a y - a x‖ ≤ ε * ‖a y - a x‖ := by
    linarith [mul_le_mul_of_nonneg_right hyc.le (norm_nonneg (a y - a x))]
  have h₁ := h.support_compare hS hC (half_pos hε) hCd hR' (mem_extChartAt_source x) β.eq_one
    hv hy.2.1.self_of_nhds (ht'.trans hyr.le) hc.self_of_nhds
  have h₂ := h.support_compare hS hC (half_pos hε) hCd hR' hy.1 hy.2.1.self_of_nhds
    hu β.eq_one (by change C * ‖a x - a y‖^2 + ε/2 * ‖a x - a y‖ ≤ 1
                    rw [norm_sub_rev]; exact ht'.trans hyr.le) hy'
  dsimp only at h₁ h₂
  rw [he'] at h₁
  rw [he,norm_sub_rev] at h₂
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by linarith only [h₂.trans ht'],h₁.trans ht'⟩

theorem supported_curve (h : LocalPairs g S) (hS : SupportedForm B) {γ : ℝ → M} {s : ℝ}
    (hγ : MDifferentiableAt Iᵣ I γ s)
    (hB : ∀ u z v : TangentSpace I (γ s), metricNabla0S g B (γ s) (vec3 v u z) = 0) :
    HasDerivAt (fun t => pairSupport S B (γ t)) 0 s := by
  let a := extChartAt I (γ s)
  have hd : DifferentiableAt ℝ (a ∘ γ) s :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((mdifferentiableAt_extChartAt (mem_chart_source H (γ s))).comp s hγ)
  rw [hasDerivAt_iff_isLittleO]
  simp only [smul_zero,sub_zero]
  exact ((h.support_flat hS hB).comp_tendsto hγ.continuousAt).trans_isBigO hd.isBigO_sub

theorem support_curve (h : LocalPairs g S) {γ : ℝ → M} {s : ℝ}
    (hγ : MDifferentiableAt Iᵣ I γ s)
    (hB : ∀ u z v : TangentSpace I (γ s), metricNabla0S g B (γ s) (vec3 v u z) = 0) :
    HasDerivAt (fun t => pairSupport S B (γ t)) 0 s := by
  let β := Classical.arbitrary (SmoothBumpFunction I (γ s))
  let A : B₂ := ⟨fun y => β y • B y,β.contMDiff.smul_section B.contMDiff⟩
  have hA : SupportedForm A := by
    refine ⟨tsupport (β : M → ℝ),β.hasCompactSupport,fun y hy z w => ?_⟩
    change (β y • B y) (vec2 z w) = 0
    rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
    rfl
  have hag : ∀ᶠ y in 𝓝 (γ s), A y = B y := by
    filter_upwards [β.eventuallyEq_one] with y hy
    change β y • B y = B y
    rw [show β y = 1 from hy,one_smul]
  have hn : ∀ u z v : TangentSpace I (γ s), metricNabla0S g A (γ s) (vec3 v u z) = 0 := by
    intro u z v
    have he := ((metricCov g).multilinear 2).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (s := univ) (σ := fun y => A y) (σ' := fun y => B y)
      (A.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (B.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) univ_mem hag
    have hv : vec3 (I := I) v u z = Fin.cons v (vec2 u z) := by funext i; fin_cases i <;> rfl
    rw [← hB u z v,hv,metricNabla0S_apply,metricNabla0S_apply,
      totalNabla0SFun_apply_eq_multilinear,totalNabla0SFun_apply_eq_multilinear]
    exact congrArg (fun C => (C v) (vec2 (I := I) u z)) he
  refine (h.supported_curve hA hγ hn).congr_of_eventuallyEq ?_
  filter_upwards [hγ.continuousAt.eventually hag] with t ht
  unfold pairSupport
  apply congrArg sSup
  apply Set.image_congr
  intro p hp
  have he : A p.proj = B p.proj := by rw [show p.proj = γ t from hp.2]; exact ht
  change B p.proj (vec2 p.left p.right) = A p.proj (vec2 p.left p.right)
  rw [he]

end LocalPairs



end AncientKRF.TwoPlanes
end
