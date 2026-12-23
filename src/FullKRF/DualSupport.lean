import FullKRF.DualBase
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-! # Supports from one-sided variations in the compact dual base -/
noncomputable section
open Set Filter Topology
namespace AncientKRF
namespace Paper
set_option maxHeartbeats 520000
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => X →L[ℝ] ℝ

namespace DualSlice
variable {L : Set (X →L[ℝ] ℝ)} {S T : X} {p : X →L[ℝ] ℝ}

theorem UnitPoint.test (h : UnitPoint L S) :
    cone L T ↔ ∀ p ∈ base L S, 0 ≤ p T := by
  refine ⟨fun ht _ hp => hp.2 T ht,fun ht l hl => ?_⟩
  rcases (h.mem l hl).eq_or_lt with hz | hpos
  · obtain ⟨r,hr⟩ := h.dom (-T)
    have hh := hr l hl
    rwa [map_sub,map_smul,smul_eq_mul,← hz,mul_zero,map_neg,zero_sub,neg_neg] at hh
  have hp : (l S)⁻¹ • l ∈ base L S := by
    refine ⟨?_,fun Y hy => mul_nonneg (inv_nonneg.mpr hpos.le) (hy l hl)⟩
    exact inv_mul_cancel₀ hpos.ne'
  have hh : 0 ≤ (l S)⁻¹ * l T := ht _ hp
  exact nonneg_of_mul_nonneg_right hh (inv_pos.mpr hpos)

theorem UnitPoint.support (h : UnitPoint L S) (hp : p ∈ base L S)
    (hm : ∀ q ∈ base L S, p T ≤ q T) :
    cone L (T - p T • S) ∧ p (T - p T • S) = 0 := by
  constructor
  · apply h.test.mpr
    intro q hq
    rw [map_sub,map_smul,smul_eq_mul,hq.1,mul_one,sub_nonneg]
    exact hm _ hq
  rw [map_sub,map_smul,smul_eq_mul,hp.1,mul_one,sub_self]

theorem supporting_of_touch {φ : D → ℝ} {U : X} (hp : p ∈ base L S)
    (hd : ∀ q ∈ base L S, HasDerivAt (fun t : ℝ => φ ((1-t) • p + t • q))
      (q U - p U) 0)
    (hm : ∀ᶠ q in 𝓝[base L S] p, p T - φ p ≤ q T - φ q) :
    ∀ q ∈ base L S, p (T-U) ≤ q (T-U) := by
  intro q hq
  let a (t : ℝ) := (1-t) • p + t • q
  have ha : a 0 = p := by simp [a]
  have hc : Tendsto a (𝓝[>] (0:ℝ)) (𝓝[base L S] p) := by
    have hh : Continuous a := by unfold a; fun_prop
    refine tendsto_nhdsWithin_iff.mpr ⟨by rw [← ha]; exact (hh.tendsto 0).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact convex L S hp hq (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel _ _)
  have he : HasDerivAt (fun t => a t T) (-1 * p T + 1 * q T) 0 := by
    exact (((hasDerivAt_id' (0:ℝ)).const_sub 1).mul_const (p T)).add
      ((hasDerivAt_id' (0:ℝ)).mul_const (q T))
  have hf := he.sub (hd q hq)
  have hn : 0 ≤ -1 * p T + 1 * q T - (q U - p U) := by
    apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsGT_le_nhdsNE 0))
    filter_upwards [hc.eventually hm,self_mem_nhdsWithin] with t ht ht'
    rw [slope_def_field,sub_zero]
    apply div_nonneg _ (le_of_lt ht')
    change 0 ≤ (a t T - φ (a t)) - (a 0 T - φ (a 0))
    rw [ha]
    exact sub_nonneg.mpr ht
  rw [map_sub,map_sub]
  linarith only [hn]

end DualSlice

end Paper
end AncientKRF
end
