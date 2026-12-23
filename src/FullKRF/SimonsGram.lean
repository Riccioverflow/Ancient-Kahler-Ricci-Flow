import FullKRF.SimonsSystem

/-! # A normal pair with positive Gram determinant prevents transitivity -/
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


theorem nontransitive_of_gram (hs : System H)
    (hp : 0 < ⟪x,x⟫ * ⟪y,y⟫ - ⟪x,y⟫ ^ 2)
    (hz : ∀ A ∈ H, ⟪A x,y⟫ = 0) : Nontransitive H := by
  let z := ⟪x,x⟫ • y - ⟪x,y⟫ • x
  have he : ⟪z,y⟫ = ⟪x,x⟫ * ⟪y,y⟫ - ⟪x,y⟫ ^ 2 := by
    simp only [z,inner_sub_left,real_inner_smul_left,pow_two]
  refine ⟨x,z,?_,?_,?_,(normal H x).sub_mem
    ((normal H x).smul_mem _ (mem_normal.mpr hz)) ((normal H x).smul_mem _ (hs.self x))⟩
  · intro hx
    simp [hx] at hp
  · intro hz'
    rw [← he,hz',inner_zero_left] at hp
    exact lt_irrefl _ hp
  unfold z
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,mul_comm,
    sub_self]


end AncientKRF.Paper.Simons
end
