import KRFRank.LineDerivatives
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A local minimum transverse to a linear space of critical points -/
noncomputable section
open Set Filter ContinuousLinearMap
open scoped Topology ContDiff

namespace AncientKRF.Soliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ} {x v : E} {s b : ℝ}
variable [FiniteDimensional ℝ E] {P : E →L[ℝ] E}

set_option maxHeartbeats 1500000

theorem quad_pos_near (hd : ContDiffAt ℝ 2 F (0:E))
    (hp : ∀ v : E, P v = 0 → v ≠ 0 → 0 < quadDeriv F 0 v) :
    ∀ᶠ u in 𝓝 (0:E), ∀ v : E, P v = 0 → v ≠ 0 → 0 < quadDeriv F u v := by
  let K := Metric.sphere (0:E) 1 ∩ {v | P v = 0}
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right (isClosed_eq P.continuous continuous_const)
  have hh : ∀ᶠ u in 𝓝 (0:E), ∀ v ∈ K, 0 < quadDeriv F u v := by
    apply hK.eventually_forall_of_forall_eventually (P := fun u v => 0 < quadDeriv F u v)
    intro v hv
    have h₁ : ‖v‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hv.1
    have h₂ := hp v hv.2 (by intro he; rw [he,norm_zero] at h₁; exact zero_ne_one h₁)
    have hf : ContinuousAt (fun p : E × E => fderiv ℝ (fderiv ℝ F) p.1) (0,v) :=
      (quadDeriv_continuous hd).comp (f := @Prod.fst E E) continuous_fst.continuousAt
    have hs : ContinuousAt (fun p : E × E => p.2) (0,v) := continuous_snd.continuousAt
    have h₃ := (hf.clm_apply hs).clm_apply hs
    exact h₃.eventually (Ioi_mem_nhds h₂)
  filter_upwards [hh] with u hu
  intro v hv hn
  have hv' : ‖v‖⁻¹ • v ∈ K := by
    constructor
    · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
        (inv_pos.mpr (norm_pos_iff.mpr hn)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
    exact (map_smul P _ v).trans (by rw [hv,smul_zero])
  have h := hu _ hv'
  simp only [quadDeriv,map_smul,smul_apply,smul_eq_mul] at h
  have hh' := (inv_pos.mpr (norm_pos_iff.mpr hn)).le
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h hh') hh'

theorem minimum_projection (hd : ContDiffAt ℝ 2 F (0:E))
    (he : ∀ u, P (P u) = P u)
    (hc : ∀ᶠ u in 𝓝 (0:E), F (P u) = F 0 ∧ fderiv ℝ F (P u) = 0)
    (hp : ∀ v : E, P v = 0 → v ≠ 0 → 0 < quadDeriv F 0 v) :
    ∀ᶠ u in 𝓝 (0:E), F u ≤ F 0 → u = P u := by
  let A (u : E) (t : ℝ) := P u + t • (u - P u)
  have ha : Continuous (fun z : E × ℝ => A z.1 z.2) :=
    (P.continuous.comp continuous_fst).add
      (continuous_snd.smul (continuous_fst.sub (P.continuous.comp continuous_fst)))
  have hh : ∀ᶠ u in 𝓝 (0:E), ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 F (A u t) ∧
      ∀ v : E, P v = 0 → v ≠ 0 → 0 < quadDeriv F (A u t) v := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have ht : Tendsto (fun z : E × ℝ => A z.1 z.2) (𝓝 (0,t)) (𝓝 0) := by
      have h : A 0 t = 0 := by simp [A]
      simpa only [h] using (ha.continuousAt (x := ((0:E),t))).tendsto
    exact ht.eventually ((hd.eventually (by simp)).and (quad_pos_near hd hp))
  filter_upwards [hh,hc] with u hu hf
  intro h
  by_contra hn
  have hk : P (u - P u) = 0 := by rw [map_sub,he,sub_self]
  have hlt := line_increase (x := P u) (v := u - P u) zero_lt_one
    (fun t ht => (hu t ht).1) (by rw [hf.2,zero_apply])
    (fun t ht => (hu t ht).2 _ hk (sub_ne_zero.mpr hn))
  rw [one_smul,add_comm (P u),sub_add_cancel,hf.1] at hlt
  exact h.not_gt hlt

end AncientKRF.Soliton
end
