import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module

/-! # A rotating vector in a fixed tangent space -/
namespace AncientKRF.TwoPlanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem negative_rotation (L : E →L[ℝ] E) (hl : ∀ v, L (L v) = -v)
    (U : ℝ → E) (hd : ∀ θ, HasDerivAt U (-L (U θ)) θ) (θ : ℝ) :
    U θ = Real.cos θ • U 0 - Real.sin θ • L (U 0) := by
  let F := fun s => Real.cos s • U s + Real.sin s • L (U s)
  have hf (s : ℝ) : HasDerivAt F 0 s := by
    have he := L.hasFDerivAt.comp_hasDerivAt s (hd s)
    rw [map_neg,hl,neg_neg] at he
    apply (((Real.hasDerivAt_cos s).smul (hd s)).add ((Real.hasDerivAt_sin s).smul he)).congr_deriv
    simp only [Function.comp_apply]
    module
  have he := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) θ 0
  simp only [F,Real.cos_zero,one_smul,Real.sin_zero,zero_smul,add_zero] at he
  rw [← he,map_add,map_smul,map_smul,hl]
  calc
    U θ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) • U θ := by rw [Real.sin_sq_add_cos_sq,one_smul]
    _ = _ := by module

end AncientKRF.TwoPlanes
