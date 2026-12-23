import KRFRank.LocalSupport

/-! # Cone comparison for compactly supported mixed tests without compactness of the manifold -/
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

namespace LocalPairs

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem cone_maximum (h : LocalPairs g S) (hB : SupportedForm B)
    (β : SmoothBumpFunction I x) (r : E) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    {y : M} (hzero : chartCost β r y = 0) :
    ∃ q ∈ S, 0 ≤ mixedOn B q - C * chartCost β r q.proj - ε * Real.sqrt (chartCost β r q.proj) ∧
      ∀ p ∈ S,
      mixedOn B p - C * chartCost β r p.proj - ε * Real.sqrt (chartCost β r p.proj) ≤
      mixedOn B q - C * chartCost β r q.proj - ε * Real.sqrt (chartCost β r q.proj) := by
  obtain ⟨K,hK,hb⟩ := hB
  obtain ⟨u,hu⟩ := h.zero y
  let f := fun p : TP => mixedOn B p - C * chartCost β r p.proj - ε * Real.sqrt (chartCost β r p.proj)
  have hc : Continuous (fun p : TP => chartCost β r p.proj) :=
    (chartCost_smooth β r).continuous.comp TangentPair.continuous_proj
  have hf : Continuous f := ((continuous_mixed B).sub (continuous_const.mul hc)).sub
    (continuous_const.mul (Real.continuous_sqrt.comp hc))
  have hu' : (⟨y,u,0⟩ : TP) ∈ S ∩ {p | p.proj ∈ insert y K} :=
    ⟨hu,mem_insert y K⟩
  obtain ⟨q,hq,hm⟩ := (h.proper _ (hK.insert y)).exists_isMaxOn ⟨_,hu'⟩ hf.continuousOn
  have h₀ : f ⟨y,u,0⟩ = 0 := by
    change formAt B y u 0 - C*chartCost β r y - ε*Real.sqrt (chartCost β r y) = 0
    simp [hzero]
  have hn : 0 ≤ f q := h₀.symm.trans_le (hm hu')
  refine ⟨q,hq.1,hn,fun p hp => ?_⟩
  by_cases hy : p.proj ∈ K
  · exact hm (show p ∈ S ∩ {p | p.proj ∈ insert y K} from ⟨hp,mem_insert_of_mem _ hy⟩)
  rw [mixedOn,hb _ hy]
  have hz := chartCost_nonneg β r p.proj
  exact le_trans (sub_nonpos.mpr ((sub_nonpos.mpr (mul_nonneg hC.le hz)).trans
    (mul_nonneg hε.le (Real.sqrt_nonneg _)))) hn

omit [BoundarylessManifold I M] [CompleteSpace E]

theorem cone_zero (h : LocalPairs g S) (hB : SupportedForm B) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    {β : SmoothBumpFunction I x} {r : E} {q : TP} (hq : q ∈ S)
    (hpos : 0 ≤ mixedOn B q - C * chartCost β r q.proj - ε * Real.sqrt (chartCost β r q.proj))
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
  have hnn : ∀ y, 0 ≤ f y := fun y =>
    mul_nonneg (add_nonneg (by positivity) hC) (chartCost_nonneg β r y)
  have hv' : 0 ≤ mixedOn B q - f q.proj := by
    change 0 ≤ mixedOn B q - D*z
    change 0 ≤ mixedOn B q - C*z - ε*Real.sqrt z at hpos
    have ht := congrArg (fun t => t * Real.sqrt z) hD
    rw [mul_assoc,mul_assoc (2:ℝ),Real.mul_self_sqrt hz.le] at ht
    linarith only [ht,hpos,mul_nonneg hε.le (Real.sqrt_nonneg z)]
  obtain ⟨p,hp,hh,hd⟩ := h.test q hq B f hB hnn hv'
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

end LocalPairs


namespace LocalPairs
omit [BoundarylessManifold I M] [CompleteSpace E]

theorem support_compare (h : LocalPairs g S) (hB : SupportedForm B)
    {C ε d R : ℝ} (hC : 0 < C) (hε : 0 < ε) (hCd : 2*R+1 ≤ C*d)
    (hR : ∀ p ∈ S, |mixedOn B p| ≤ R)
    {β : SmoothBumpFunction I x} {y : M} (hy : y ∈ (extChartAt I x).source) (hyβ : β y = 1)
    {p : TP} (hp : p ∈ S) (hb : β p.proj = 1)
    (hh : let t := ‖extChartAt I x p.proj - extChartAt I x y‖
          C*t^2 + ε*t ≤ 1)
    (hl : ∀ z, chartCost β (extChartAt I x y) z ≤ d →
      z ∈ (extChartAt I x).source ∧ (β =ᶠ[𝓝 z] 1) ∧
      ∀ u a : TangentSpace I z, (⟨z,u,a⟩ : TP) ∈ S →
      ∀ w : E, |mixedFunctional g B x ⟨z,u,a⟩ w| ≤ ε/2 * ‖w‖) :
    let t := ‖extChartAt I x p.proj - extChartAt I x y‖
    mixedOn B p - pairSupport S B y ≤ C*t^2 + ε*t := by
  let r := extChartAt I x y
  have hzero : chartCost β r y = 0 := by rw [chartCost_eq β hyβ]; simp [r]
  obtain ⟨q,hq,h₀,hm⟩ := h.cone_maximum hB β r hC hε hzero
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
  have hz := h.cone_zero hB hC.le hε hq h₀ hm (fun z h' => hl z (h'.trans hd))
  obtain ⟨hs,hβ,_⟩ := hl q.proj hd
  rw [hz,Real.sqrt_zero,mul_zero,mul_zero,sub_zero,sub_zero] at hk
  rw [chartCost_eq β hβ.self_of_nhds] at hz
  have he : q.proj = y := (extChartAt I x).injOn hs hy (by simpa [sub_eq_zero,r] using hz)
  have hle := h.le_support B hq
  rw [he] at hle
  dsimp only
  unfold r at hk
  linarith

end LocalPairs



end AncientKRF.TwoPlanes
end
