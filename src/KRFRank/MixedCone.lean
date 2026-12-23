import KRFRank.MixedFunctional
import KRFRank.ConeComparison
import KRFRank.PairSupport

/-! # Local cone comparison for mixed tensor tests on pairs -/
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


section
omit [BoundarylessManifold I M] [I.Boundaryless] [CompleteSpace E]

theorem HorizontalPairs.small_derivatives (h : HorizontalPairs g S)
    (hB : ∀ u a v : TangentSpace I x, metricNabla0S g B x (vec3 v u a) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ u a : TangentSpace I y, (⟨y,u,a⟩ : TP) ∈ S →
      ∀ w : E, |mixedFunctional g B x ⟨y,u,a⟩ w| ≤ ε * ‖w‖ := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨D,hD,he⟩ := mixedFunctional_extension g B x
  let A := (S ×ˢ Metric.sphere (0 : E) 1) ∩ {q : TP × E | ε ≤ |D q|}
  let pr := fun q : TP × E => q.1.proj
  have hc : IsCompact A := (h.compact.prod (isCompact_sphere (0 : E) 1)).inter_right
    (isClosed_le continuous_const hD.abs)
  have hp : Continuous pr := TangentPair.continuous_proj.comp continuous_fst
  have hn : x ∈ (pr '' A)ᶜ := by
    rintro ⟨⟨⟨y,u,a⟩,v⟩,hv,hx⟩
    change y = x at hx
    subst y
    have hh : ε ≤ |D (⟨x,u,a⟩,v)| := hv.2
    rw [he.self_of_nhds] at hh
    change ε ≤ |metricNabla0S g B x (vec3 (tangentConstInChart (I := I) x v x) u a)| at hh
    rw [hB,abs_zero] at hh
    exact hε.not_ge hh
  filter_upwards [(hc.image hp).isClosed.isOpen_compl.mem_nhds hn,he] with y hy hE
  intro u a hu v
  by_cases hv : v = 0
  · simp [hv]
  let w := ‖v‖⁻¹ • v
  have hh : |D (⟨y,u,a⟩,w)| < ε := by
    by_contra! hh
    exact hy ⟨(⟨y,u,a⟩,w),⟨⟨hu,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩,hh⟩,rfl⟩
  rw [hE] at hh
  dsimp only [w] at hh
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < ‖v‖⁻¹),
    inv_mul_lt_iff₀ (norm_pos_iff.mpr hv),mul_comm] at hh
  exact hh.le


end
namespace HorizontalPairs

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem cone_maximum [Nonempty M] (h : HorizontalPairs g S) (B : B₂)
    (β : SmoothBumpFunction I x) (r : E) (C ε : ℝ) :
    ∃ q ∈ S, ∀ p ∈ S,
      mixedOn B p - C * chartCost β r p.proj - ε * Real.sqrt (chartCost β r p.proj) ≤
      mixedOn B q - C * chartCost β r q.proj - ε * Real.sqrt (chartCost β r q.proj) := by
  have hc : Continuous (fun p : TP => chartCost β r p.proj) :=
    (chartCost_smooth β r).continuous.comp TangentPair.continuous_proj
  have hb : Continuous (mixedOn B) := continuous_mixed B
  obtain ⟨p,hp,hm⟩ := h.compact.exists_isMaxOn (by obtain ⟨p,hp,_⟩ := h.projects (Classical.arbitrary M); exact ⟨p,hp⟩) <|
    ((hb.sub (continuous_const (y := C) |>.mul hc)).sub
      (continuous_const (y := ε) |>.mul (Real.continuous_sqrt.comp hc))).continuousOn
  exact ⟨p,hp,fun _ hq => hm hq⟩

end HorizontalPairs


namespace HorizontalPairs
omit [BoundarylessManifold I M] [CompleteSpace E]

theorem cone_zero (h : HorizontalPairs g S) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    {β : SmoothBumpFunction I x} {r : E} {q : TP} (hq : q ∈ S)
    (hm : ∀ p ∈ S,
      mixedOn B p - C * chartCost β r p.proj - ε * Real.sqrt (chartCost β r p.proj) ≤
      mixedOn B q - C * chartCost β r q.proj - ε * Real.sqrt (chartCost β r q.proj))
    (hl : ∀ y, chartCost β r y ≤ chartCost β r q.proj →
      y ∈ (extChartAt I x).source ∧ (β =ᶠ[𝓝 y] 1) ∧
      ∀ u a : TangentSpace I y, (⟨y,u,a⟩ : TP) ∈ S →
      ∀ w : E, |mixedFunctional g B x ⟨y,u,a⟩ w| ≤ ε/2 * ‖w‖) :
    chartCost β r q.proj = 0 := by
  by_contra hn
  let z := chartCost β r q.proj
  have hz : 0 < z := lt_of_le_of_ne (chartCost_nonneg β r q.proj) (Ne.symm hn)
  let D := ε/(2*Real.sqrt z) + C
  have hD : (D-C)*(2*Real.sqrt z) = ε := by
    unfold D
    rw [add_sub_cancel_right,div_mul_cancel₀ _ (by positivity)]
  let f : Fn := ⟨fun y => D*chartCost β r y,contMDiff_const.mul (chartCost_smooth β r)⟩
  obtain ⟨p,hp,hh,hd⟩ := h.test q hq B f
  have he : chartCost β r p.proj = z :=
    HorizontalSet.cone_contact_radius hz (chartCost_nonneg β r p.proj) hD hε (hm p hp) hh
  obtain ⟨hs,hb,hsmall⟩ := hl p.proj he.le
  let w := extChartAt I x p.proj - r
  have hw : ‖w‖^2 = z := (chartCost_eq β hb.self_of_nhds).symm.trans he
  have hf : HasDerivAt (fun t : ℝ => D*t) D (‖w‖^2) := by
    simpa only [mul_one] using (hasDerivAt_id' (‖w‖^2)).const_mul D
  have hd' := chartCost_radial (r := r) hs hb hf f.contMDiff
  have hv : mixedFunctional g B x p w = D * (2*‖w‖^2) :=
    (hd _).trans hd'
  have hl' : D * (2*‖w‖^2) ≤ ε/2 * ‖w‖ := by
    rw [← hv]
    exact (le_abs_self _).trans (hsmall p.left p.right hp w)
  have hsq : Real.sqrt z = ‖w‖ := by rw [← hw,Real.sqrt_sq (norm_nonneg _)]
  rw [hsq] at hD
  have hn' : 0 < ‖w‖ := hsq ▸ Real.sqrt_pos.mpr hz
  have hd'' := congrArg (fun a => a * ‖w‖) hD
  linarith [mul_pos hε hn',mul_nonneg hC (sq_nonneg ‖w‖)]

end HorizontalPairs


namespace HorizontalPairs
omit [BoundarylessManifold I M] [CompleteSpace E]

theorem support_compare (h : HorizontalPairs g S)
    {C ε d R : ℝ} (hC : 0 < C) (hε : 0 < ε) (hCd : 2*R+1 ≤ C*d)
    (hR : ∀ p ∈ S, |mixedOn B p| ≤ R)
    {β : SmoothBumpFunction I x} {y : M} (hy : y ∈ (extChartAt I x).source)
    {p : TP} (hp : p ∈ S) (hb : β p.proj = 1)
    (hh : let t := ‖extChartAt I x p.proj - extChartAt I x y‖
          C*t^2 + ε*t ≤ 1)
    (hl : ∀ z, chartCost β (extChartAt I x y) z ≤ d →
      z ∈ (extChartAt I x).source ∧ (β =ᶠ[𝓝 z] 1) ∧
      ∀ u a : TangentSpace I z, (⟨z,u,a⟩ : TP) ∈ S →
      ∀ w : E, |mixedFunctional g B x ⟨z,u,a⟩ w| ≤ ε/2 * ‖w‖) :
    let t := ‖extChartAt I x p.proj - extChartAt I x y‖
    mixedOn B p - pairSupport S B y ≤ C*t^2 + ε*t := by
  let : Nonempty M := ⟨x⟩
  let r := extChartAt I x y
  obtain ⟨q,hq,hm⟩ := h.cone_maximum B β r C ε
  have hk := hm p hp
  rw [chartCost_eq β hb,Real.sqrt_sq (norm_nonneg _)] at hk
  have hd : chartCost β r q.proj ≤ d := by
    apply le_of_mul_le_mul_left _ hC
    have hp' := (abs_le.mp (hR p hp)).1
    have hq' := (abs_le.mp (hR q hq)).2
    have hn := mul_nonneg hε.le (Real.sqrt_nonneg (chartCost β r q.proj))
    dsimp only at hh
    unfold r at *
    linarith
  have hz := h.cone_zero hC.le hε hq hm (fun z h' => hl z (h'.trans hd))
  obtain ⟨hs,hβ,_⟩ := hl q.proj hd
  rw [hz,Real.sqrt_zero,mul_zero,mul_zero,sub_zero,sub_zero] at hk
  rw [chartCost_eq β hβ.self_of_nhds] at hz
  have he : q.proj = y := (extChartAt I x).injOn hs hy (by simpa [sub_eq_zero,r] using hz)
  have hle := h.le_support B hq
  rw [he] at hle
  dsimp only
  unfold r at hk
  linarith

end HorizontalPairs


end AncientKRF.TwoPlanes
end
