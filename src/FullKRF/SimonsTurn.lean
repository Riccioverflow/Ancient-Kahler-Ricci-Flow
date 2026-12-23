import FullKRF.SimonsSmallRange

/-! # A one-dimensional minimal range forces every infinitesimal rotation -/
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

def turn (x y : V) : EndV := elementary x y - elementary y x

theorem turn_apply (x y z : V) : turn x y z = ⟪x,z⟫ • y - ⟪y,z⟫ • x := rfl

theorem Transitive.turn_axis (hs : Transitive H) (hp : MinimalProjection H P)
    (hx : P x = x) (he : ⟪x,x⟫ = 1) (hl : ∀ v, P v = ⟪x,v⟫ • x) (a : V) :
    turn x a ∈ H := by
  have ha : P (a - ⟪x,a⟫ • x) = 0 := by rw [map_sub,map_smul,hx,hl a,sub_self]
  obtain ⟨A,hA,hw⟩ := hs.across hp hx ha (unit_ne_zero he)
  have hh : turn x a = A := by
    ext v
    have h := hA.flip v
    have hi := hs.skew hA.mem x v
    rw [hw] at hi
    rw [turn_apply,← h,hl (A v),hl v,map_smul,hw,← neg_eq_iff_eq_neg.mpr hi,
      inner_sub_left,real_inner_smul_left]
    module
  exact hh.symm ▸ hA.mem

theorem Transitive.turn_all (hs : Transitive H) (hp : MinimalProjection H P)
    (hx : P x = x) (he : ⟪x,x⟫ = 1) (hl : ∀ v, P v = ⟪x,v⟫ • x) (a b : V) :
    turn a b ∈ H := by
  have ha := hs.turn_axis hp hx he hl a
  have hb := hs.turn_axis hp hx he hl b
  have hh : turn a b = turn x a * turn x b - turn x b * turn x a +
      ⟪x,a⟫ • turn x b - ⟪x,b⟫ • turn x a := by
    ext z
    simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,mul_apply_eq_comp,
      turn_apply,inner_sub_right,real_inner_smul_right,he,real_inner_comm a b,real_inner_comm x a,
      real_inner_comm x b]
    module
  rw [hh]
  exact H.sub_mem (H.add_mem (hs.closed ha hb) (H.smul_mem _ hb)) (H.smul_mem _ ha)

end AncientKRF.Paper.Simons
end
