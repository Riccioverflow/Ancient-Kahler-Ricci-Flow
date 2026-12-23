import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Directional second derivatives and monotonicity on line segments -/
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace AncientKRF.Soliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ} {x v : E} {s b : ℝ}

def quadDeriv (F : E → ℝ) (x v : E) : ℝ := fderiv ℝ (fderiv ℝ F) x v v

theorem line_derivs (h : ContDiffAt ℝ 2 F (x + s • v)) :
    HasDerivAt (fun t : ℝ => F (x + t • v)) (fderiv ℝ F (x + s • v) v) s ∧
    HasDerivAt (fun t : ℝ => fderiv ℝ F (x + t • v) v) (quadDeriv F (x + s • v) v) s := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v s := by
    simpa using (((hasDerivAt_id' s).smul_const v).const_add x)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ F) (x + s • v) := h.fderiv_right (by norm_num)
  refine ⟨(h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hl,?_⟩
  have he := (hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hl
  have hh := he.clm_apply (hasDerivAt_const s v)
  rw [map_zero,add_zero] at hh
  exact hh

theorem quadDeriv_continuous (h : ContDiffAt ℝ 2 F x) :
    ContinuousAt (fderiv ℝ (fderiv ℝ F)) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ F) x := h.fderiv_right (by norm_num)
  exact (hd.fderiv_right (m := 0) (by norm_num)).continuousAt

theorem quadDeriv_line (h : ContDiffAt ℝ 2 F (0:E)) (v : E) :
    deriv (deriv (fun t : ℝ => F (t • v))) 0 = quadDeriv F 0 v := by
  have ht : Tendsto (fun t : ℝ => (0:E) + t • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    simpa only [zero_smul,zero_add] using (hc.continuousAt (x := 0)).tendsto
  have he : deriv (fun t : ℝ => F ((0:E) + t • v)) =ᶠ[𝓝 0]
      fun t => fderiv ℝ F ((0:E) + t • v) v := by
    filter_upwards [ht.eventually (h.eventually (by simp))] with t ht'
    exact (line_derivs ht').1.deriv
  have hh := (line_derivs (s := 0) (x := (0:E)) (v := v) (by simpa using h)).2.deriv
  simpa using he.deriv_eq.trans hh

theorem line_decrease (hb : 0 < b)
    (hd : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 2 F (x + t • v))
    (hn : (∀ t ∈ Icc 0 b, fderiv ℝ F (x + t • v) v < 0) ∨
      (fderiv ℝ F x v ≤ 0 ∧ ∀ t ∈ Icc 0 b, quadDeriv F (x + t • v) v < 0)) :
    F (x + b • v) < F x := by
  have h (t) (ht : t ∈ Icc 0 b) := line_derivs (hd t ht)
  have h₁ (t) (ht : t ∈ Ioo 0 b) : fderiv ℝ F (x + t • v) v < 0 := by
    rcases hn with hn | ⟨h₀,hn⟩
    · exact hn t (Ioo_subset_Icc_self ht)
    have he : StrictAntiOn (fun t : ℝ => fderiv ℝ F (x + t • v) v) (Icc 0 b) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun u hu => (h u hu).2.continuousAt.continuousWithinAt)
      exact fun u hu => (h u (interior_subset hu)).2.deriv.trans_lt (hn u (interior_subset hu))
    have hi := he (left_mem_Icc.mpr hb.le) (Ioo_subset_Icc_self ht) ht.1
    simp only [zero_smul,add_zero] at hi
    exact hi.trans_le h₀
  have he : StrictAntiOn (fun t : ℝ => F (x + t • v)) (Icc 0 b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun u hu => (h u hu).1.continuousAt.continuousWithinAt)
    intro t ht
    rw [(h t (interior_subset ht)).1.deriv]
    exact h₁ t (by rwa [interior_Icc] at ht)
  simpa only [zero_smul,add_zero] using he (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb

theorem line_increase (hb : 0 < b)
    (hd : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 2 F (x + t • v)) (h₀ : fderiv ℝ F x v = 0)
    (hn : ∀ t ∈ Icc 0 b, 0 < quadDeriv F (x + t • v) v) :
    F x < F (x + b • v) := by
  have h (t) (ht : t ∈ Icc 0 b) := line_derivs (hd t ht)
  have he : StrictMonoOn (fun t : ℝ => fderiv ℝ F (x + t • v) v) (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u hu => (h u hu).2.continuousAt.continuousWithinAt)
    exact fun u hu => (hn u (interior_subset hu)).trans_eq (h u (interior_subset hu)).2.deriv.symm
  have hm : StrictMonoOn (fun t : ℝ => F (x + t • v)) (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u hu => (h u hu).1.continuousAt.continuousWithinAt)
    intro u hu
    have ht := interior_subset hu
    rw [(h u ht).1.deriv]
    rw [interior_Icc] at hu
    simpa only [zero_smul,add_zero,h₀] using he (left_mem_Icc.mpr hb.le) ht hu.1
  simpa only [zero_smul,add_zero] using hm (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb

end AncientKRF.Soliton
end
