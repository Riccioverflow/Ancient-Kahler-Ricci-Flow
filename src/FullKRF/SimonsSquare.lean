import FullKRF.SimonsJordan

/-! # Closure under commutators, squares and compression by symmetric maps -/
noncomputable section
namespace AncientKRF.Paper.Simons
open Rigidity CurvatureTrace
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "EndV" => Module.End ℝ V
local notation "𝓡" => Rigidity.Operator V
variable {H : Submodule ℝ (Module.End ℝ V)}
    {R T : Rigidity.Operator V} {A B : Module.End ℝ V} {x y z w : V}
    {U : Submodule ℝ (Rigidity.Operator V)} {E : Submodule ℝ V}

variable [FiniteDimensional ℝ V]
namespace Jordan

theorem comm (ha : Jordan H A) (hb : Jordan H B) (hs : System H) :
    A * B - B * A ∈ H := by
  apply hs.normalizer
  · intro x y
    change ⟪A (B x) - B (A x), y⟫ = -⟪x, A (B y) - B (A y)⟫
    rw [inner_sub_left,inner_sub_right,ha.symm,hb.symm,hb.symm,ha.symm]
    ring
  · intro X hx
    convert H.sub_mem (ha.anti (hb.anti hx)) (hb.anti (ha.anti hx)) using 1
    noncomm_ring
  intro Z hz hc
  rw [mul_sub,map_sub,← mul_assoc,← mul_assoc,LinearMap.trace_mul_comm ℝ (Z * A) B,
    ← mul_assoc,hb.central Z hz hc,sub_self]

theorem square (ha : Jordan H A) (hs : System H) : Jordan H (A*A) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    rw [mul_apply_eq_comp,mul_apply_eq_comp,ha.symm,ha.symm]
  · intro X hx
    have he := H.add_mem (ha.anti (ha.anti hx)) (ha.comm (ha.act hs hx) hs)
    apply (Submodule.smul_mem_iff H (by norm_num : (2:ℝ) ≠ 0)).mp
    rw [two_smul]
    convert he using 1
    noncomm_ring
  intro Z hz hc
  rw [mul_assoc,ha.central Z hz hc,← mul_assoc,ha.central Z hz hc,mul_assoc]

theorem prod (ha : Jordan H A) (hb : Jordan H B) (hs : System H) :
    Jordan H (A * B + B * A) := by
  convert (((ha.add hb).square hs).sub (ha.square hs)).sub (hb.square hs) using 1
  noncomm_ring

theorem compress (ha : Jordan H A) (hb : Jordan H B) (hs : System H) :
    Jordan H (A * B * A) := by
  have h := (((ha.prod hb hs).prod ha hs).sub ((ha.square hs).prod hb hs)).smul (2:ℝ)⁻¹
  rw [show (A * B + B * A) * A + A * (A * B + B * A) - (A * A * B + B * (A * A)) =
    (2:ℝ) • (A * B * A) by rw [two_smul]; noncomm_ring,
    inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact h

end Jordan

end AncientKRF.Paper.Simons
end
