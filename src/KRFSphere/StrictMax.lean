import KRFSphere.Localize
import KRFSphere.Curl
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # A maximum principle on the parameter disk at first-order regularity -/
noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology
namespace AncientKRF.Sphere.Calculus
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℂ → E} {A : ℂ → E →L[ℝ] ℝ} {r : ℂ → ℝ} {p : ℂ}

theorem curl_glue (c : ℝ) (hr : ContDiffAt ℝ 1 r p)
    (ha : ContDiffAt ℝ 1 A p) (v w : ℂ) :
    curl (fun z => expNegInvGlue (r z-c) • A z) f v w p =
      expNegInvGlue (r p-c) * curl A f v w p +
      deriv expNegInvGlue (r p-c) * wedge r A f v w p := by
  have hd := ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero
    (r p-c)).hasDerivAt.comp_hasFDerivAt p
      ((hr.differentiableAt one_ne_zero).hasFDerivAt.sub_const c)
  let q := fun z => expNegInvGlue (r z-c)
  change HasFDerivAt q (deriv expNegInvGlue (r p-c) • fderiv ℝ r p) p at hd
  rw [curl_mul (r := q) hd.differentiableAt (ha.differentiableAt one_ne_zero)]
  unfold wedge
  rw [hd.fderiv,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  unfold q
  ring

/-- At a strict local maximum, a positive curl is incompatible with the
orientation inequality on a neighborhood. -/
theorem strict_max (ha : ContDiffAt ℝ 1 A p) (hf : ContDiffAt ℝ 1 f p)
    (hr : ContDiffAt ℝ 1 r p) (hm : ∀ᶠ z in 𝓝 p, z ≠ p → r z < r p)
    {v w : ℂ} (hs : ∀ᶠ z in 𝓝 p, 0 ≤ wedge r A f v w z) :
    curl A f v w p ≤ 0 := by
  by_contra! hp
  obtain ⟨g,hg,hG,he⟩ := compact_germ hf
  have hc : ContinuousAt (curl A f v w) p := by
    have h₁ := ha.continuousAt_fderiv one_ne_zero
    have h₂ := hf.continuousAt_fderiv one_ne_zero
    exact ((h₁.clm_apply continuousAt_const).clm_apply
      (h₂.clm_apply continuousAt_const)).sub
        ((h₁.clm_apply continuousAt_const).clm_apply
          (h₂.clm_apply continuousAt_const))
  let S := {z | ContDiffAt ℝ 1 A z ∧ ContDiffAt ℝ 1 r z ∧
    g =ᶠ[𝓝 z] f ∧ 0 ≤ wedge r A f v w z ∧ 0 < curl A f v w z}
  have hS : S ∈ 𝓝 p := (ha.eventually (by decide)).and
    ((hr.eventually (by decide)).and (he.eventuallyEq_nhds.and
      (hs.and (hc.eventually (lt_mem_nhds hp)))))
  obtain ⟨c,B,hc',hB,hBp,h⟩ := localize hr hm hS A
  have hreg : ContDiff ℝ 1 B := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    rcases h z with h₀ | ⟨⟨h₁,h₂,_⟩,he'⟩
    · exact (contDiffAt_const (c := (0:E →L[ℝ] ℝ))).congr_of_eventuallyEq h₀
    have hq : ContDiffAt ℝ 1 (fun x => expNegInvGlue (r x-c)) z :=
      (expNegInvGlue.contDiff (n := 1)).contDiffAt.comp z (h₂.sub contDiffAt_const)
    exact (hq.smul h₁).congr_of_eventuallyEq he'
  have heq (z) (hz : z ∈ S)
      (h' : B =ᶠ[𝓝 z] (fun y => expNegInvGlue (r y-c) • A y)) :
      expNegInvGlue (r z-c) * curl A f v w z ≤ curl B g v w z := by
    obtain ⟨h₁,h₂,he',hs',_⟩ := hz
    have hcurl : curl B g v w z = curl (fun y => expNegInvGlue (r y-c) • A y) f v w z := by
      unfold curl
      rw [h'.fderiv_eq,he'.fderiv_eq]
    rw [hcurl,curl_glue c h₂ h₁]
    exact le_add_of_nonneg_right (mul_nonneg expNegInvGlue.monotone.deriv_nonneg hs')
  apply curl_sign hreg hB hg hG (v:=v) (w:=w) (p:=p)
  · intro z
    rcases h z with h₀ | ⟨hz,h'⟩
    · unfold curl
      rw [h₀.fderiv_eq]
      simp
    exact (mul_nonneg (expNegInvGlue.nonneg _) hz.2.2.2.2.le).trans (heq z hz h')
  exact (mul_pos (expNegInvGlue.pos_of_pos (sub_pos.mpr hc')) hp).trans_le
    (heq p (mem_of_mem_nhds hS) hBp)

end AncientKRF.Sphere.Calculus
end
