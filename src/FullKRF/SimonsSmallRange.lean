import FullKRF.SimonsTriple

/-! # An explicit orthonormal description of the minimal range -/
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

variable {P : Module.End ℝ V}

theorem unit_ne_zero (hx : ⟪x,x⟫ = 1) : x ≠ 0 := by
  intro he
  simp [he] at hx

theorem scale_unit (hx : x ≠ 0) : ∃ a : ℝ, ⟪a • x,a • x⟫ = 1 := by
  refine ⟨‖x‖⁻¹,?_⟩
  rw [real_inner_self_eq_norm_sq,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),
    one_pow]

structure Pair (P : EndV) (x y : V) : Prop where
  left : P x = x
  right : P y = y
  first : ⟪x,x⟫ = 1
  second : ⟪y,y⟫ = 1
  perp : ⟪x,y⟫ = 0
  expand : ∀ v, P v = ⟪x,v⟫ • x + ⟪y,v⟫ • y

theorem MinimalProjection.small_range [FiniteDimensional ℝ V] (hp : MinimalProjection H P)
    (hn : P ≠ 1) (hs : Transitive H) (hr : Curvature H R) (hk : SectionPositive R) :
    (∃ x : V, P x = x ∧ ⟪x,x⟫ = 1 ∧ ∀ v, P v = ⟪x,v⟫ • x) ∨
      (∃ x y : V, Pair P x y) := by
  obtain ⟨u,hu,hu'⟩ := hp.vector
  obtain ⟨a,ha⟩ := scale_unit hu'
  let x := a • u
  have hx : P x = x := by rw [show x = a • u from rfl,map_smul,hu]
  have hu₁ : ⟪x,x⟫ = 1 := ha
  have horth (v : V) : ⟪x,P v - ⟪x,v⟫ • x⟫ = 0 := by
    rw [inner_sub_right,← hp.good.symm,hx,real_inner_smul_right,hu₁,mul_one,sub_self]
  by_cases ht : ∀ v, P v = ⟪x,v⟫ • x
  · exact Or.inl ⟨x,hx,hu₁,ht⟩
  push Not at ht
  obtain ⟨v,hv⟩ := ht
  obtain ⟨b,hb⟩ := scale_unit (sub_ne_zero.mpr hv)
  let y := b • (P v - ⟪x,v⟫ • x)
  have hy : P y = y := by unfold y; rw [map_smul,map_sub,hp.proj,map_smul,hx]
  have hu₂ : ⟪y,y⟫ = 1 := hb
  have he : ⟪x,y⟫ = 0 := by unfold y; rw [real_inner_smul_right,horth,mul_zero]
  clear_value y x
  refine Or.inr ⟨x,y,hx,hy,hu₁,hu₂,he,fun w => ?_⟩
  apply sub_eq_zero.mp
  by_contra hz
  obtain ⟨c,hc⟩ := scale_unit hz
  apply hp.no_three hn hs hr hk hx hy (z := c • (P w - (⟪x,w⟫ • x + ⟪y,w⟫ • y))) _
    (unit_ne_zero hu₁) (unit_ne_zero hu₂) (unit_ne_zero hc) he _ _
    (hu₁.trans hu₂.symm) (hu₁.trans hc.symm)
  · rw [map_smul,map_sub,hp.proj,map_add,map_smul,map_smul,hx,hy]
  · rw [real_inner_smul_right,← sub_sub,inner_sub_right,horth,real_inner_smul_right,he]
    ring
  rw [real_inner_smul_right,inner_sub_right,← hp.good.symm,hy,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm x y,he,hu₂]
  ring

end AncientKRF.Paper.Simons
end
