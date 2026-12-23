import KRFRank.MinimumProjection
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Quantitative comparison from positivity along the kernel of a projection -/
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace AncientKRF.Soliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ} {x v : E} {s b : ℝ}
open ContinuousLinearMap
variable {H : E → ℝ}

theorem differential_difference (hd : ContDiffAt ℝ 2 F x) (he : ContDiffAt ℝ 2 H x)
    (c : ℝ) :
    fderiv ℝ (F - c • H) x = fderiv ℝ F x - c • fderiv ℝ H x :=
  ((hd.differentiableAt (by norm_num)).hasFDerivAt.sub
    ((he.differentiableAt (by norm_num)).hasFDerivAt.const_smul c)).fderiv

theorem quad_difference (hd : ContDiffAt ℝ 2 F x) (he : ContDiffAt ℝ 2 H x)
    (c : ℝ) (v : E) :
    quadDeriv (F - c • H) x v = quadDeriv F x v - c * quadDeriv H x v := by
  have h : fderiv ℝ (F - c • H) =ᶠ[𝓝 x] fderiv ℝ F - c • fderiv ℝ H := by
    filter_upwards [hd.eventually (by simp),he.eventually (by simp)] with y hy hy'
    exact differential_difference hy hy' c
  have hd' := (hd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have he' := (he.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  unfold quadDeriv
  rw [h.fderiv_eq, (hd'.hasFDerivAt.sub (he'.hasFDerivAt.const_smul c)).fderiv]
  rfl

variable [FiniteDimensional ℝ E] {P : E →L[ℝ] E}

theorem transverse_coefficient (hd : ContDiffAt ℝ 2 F (0:E)) (he : ContDiffAt ℝ 2 H (0:E))
    (hp : ∀ v : E, P v = 0 → v ≠ 0 → 0 < quadDeriv F 0 v) :
    ∃ c > (0:ℝ), ∀ v : E, P v = 0 → v ≠ 0 → 0 < quadDeriv (F - c • H) 0 v := by
  let K := Metric.sphere (0:E) 1 ∩ {v | P v = 0}
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right (isClosed_eq P.continuous continuous_const)
  have hh : ∀ᶠ c in 𝓝 (0:ℝ), ∀ v ∈ K, 0 < quadDeriv F 0 v - c * quadDeriv H 0 v := by
    apply hK.eventually_forall_of_forall_eventually
    intro v hv
    have h₁ : ‖v‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hv.1
    have h₂ := hp v hv.2 (by intro heq; rw [heq,norm_zero] at h₁; exact zero_ne_one h₁)
    have ht : Continuous (fun z : ℝ × E => quadDeriv F 0 z.2 - z.1 * quadDeriv H 0 z.2) := by
      unfold quadDeriv
      fun_prop
    exact ht.continuousAt.eventually (Ioi_mem_nhds (by simpa using h₂))
  obtain ⟨c,hc,hc'⟩ := ((hh.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ c in 𝓝[>] (0:ℝ), c ∈ Ioi 0)).exists
  refine ⟨c,hc',?_⟩
  intro v hv hn
  have hv' : ‖v‖⁻¹ • v ∈ K := by
    constructor
    · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
        (inv_pos.mpr (norm_pos_iff.mpr hn)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
    exact (map_smul P _ v).trans (by rw [hv,smul_zero])
  have h := hc _ hv'
  rw [← quad_difference hd he] at h
  simp only [quadDeriv,map_smul,smul_apply,smul_eq_mul] at h
  have hh' := (inv_pos.mpr (norm_pos_iff.mpr hn)).le
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h hh') hh'

theorem minimum_comparison (hd : ContDiffAt ℝ 2 F (0:E)) (he : ContDiffAt ℝ 2 H (0:E))
    (hid : ∀ u, P (P u) = P u)
    (hc : ∀ᶠ u in 𝓝 (0:E), F (P u) = F 0 ∧ fderiv ℝ F (P u) = 0 ∧
      H (P u) = H 0 ∧ fderiv ℝ H (P u) = 0)
    (hp : ∀ v : E, P v = 0 → v ≠ 0 → 0 < quadDeriv F 0 v) :
    ∃ c > (0:ℝ), ∀ᶠ u in 𝓝 (0:E), c * (H u - H 0) ≤ F u - F 0 := by
  obtain ⟨c,hc',hp'⟩ := transverse_coefficient hd he hp
  let L := F - c • H
  have ht : Tendsto P (𝓝 0) (𝓝 0) := by simpa using (P.continuous.continuousAt (x := 0)).tendsto
  have hh : ∀ᶠ u in 𝓝 (0:E), L (P u) = L 0 ∧ fderiv ℝ L (P u) = 0 := by
    filter_upwards [hc,ht.eventually (hd.eventually (by simp)),
      ht.eventually (he.eventually (by simp))] with u hu hu' hu''
    unfold L
    rw [differential_difference hu' hu'',hu.2.1,hu.2.2.2,smul_zero,sub_zero]
    simp only [Pi.sub_apply,Pi.smul_apply,hu.1,hu.2.2.1,and_self]
  have hl : ContDiffAt ℝ 2 L (0:E) := hd.sub (he.const_smul c)
  refine ⟨c,hc',?_⟩
  filter_upwards [minimum_projection hl hid hh hp',hh] with u hu hu'
  have h : L 0 ≤ L u := le_of_not_gt fun hlt => hlt.ne ((congrArg L (hu hlt.le)).trans hu'.1)
  change F 0 - c * H 0 ≤ F u - c * H u at h
  linarith only [h]

end AncientKRF.Soliton
end
