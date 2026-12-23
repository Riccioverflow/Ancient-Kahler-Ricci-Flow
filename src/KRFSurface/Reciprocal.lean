import KRFSurface.Stereographic
import Mathlib.Analysis.Complex.Basic

/-! # The two stereographic parametrizations agree under reciprocal complex coordinates -/
noncomputable section
open Module
open scoped ComplexConjugate RealInnerProductSpace

namespace AncientKRF.Surface
set_option maxHeartbeats 950000

theorem reciprocal_conj {z : ℂ} (hz : z ≠ 0) :
    4 / z = (4 / ‖z‖^2 : ℝ) • conj z := by
  rw [Complex.real_smul,div_eq_iff hz,mul_assoc,mul_comm (conj z),Complex.mul_conj']
  push_cast
  have h : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem stereo_reciprocal {p : E} (hp : ‖p‖ = 1) (W : ℂ ≃ₗᵢ[ℝ] (ℝ ∙ p)ᗮ)
    {z : ℂ} (hz : z ≠ 0) :
    -stereoInvFun hp (W (-conj z)) = stereoInvFun hp (W (4/z)) := by
  apply Subtype.ext
  change -stereoInvFunAux p (W (-conj z)) = stereoInvFunAux p (W (4/z))
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [stereoInvFunAux_apply,stereoInvFunAux_apply,Submodule.norm_coe,Submodule.norm_coe,
    W.norm_map,W.norm_map,norm_div,h4,norm_neg,RCLike.norm_conj,reciprocal_conj hz,
    map_neg,map_smul,Submodule.coe_neg,Submodule.coe_smul_of_tower]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  match_scalars <;> field_simp <;> ring

end AncientKRF.Surface
end
