import FullKRF.SimonsSmallRange

/-! # Equal lengths and orthogonality on a minimal real two-plane -/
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

theorem System.diagonal (hs : System H) (ha : A ∈ H) (v : V) : ⟪v,A v⟫ = 0 := by
  rw [real_inner_comm]
  exact mem_normal.mp (hs.self v) _ ha

theorem Pair.parts (h : Pair P x y) (hs : System H) (ha : A ∈ H) :
    P (A x) = (-⟪x,A y⟫) • y ∧ P (A y) = ⟪x,A y⟫ • x := by
  constructor
  · rw [h.expand,hs.diagonal ha,zero_smul,zero_add,real_inner_comm (A x) y,hs.skew ha]
  rw [h.expand,hs.diagonal ha,zero_smul,add_zero]

theorem Pair.normal (h : Pair P x y) (hp : MinimalProjection H P) (hz : P z = 0) :
    ⟪x,z⟫ = 0 ∧ ⟪y,z⟫ = 0 := by
  have hl := hp.good.symm x z
  have hr := hp.good.symm y z
  rw [h.left,hz,inner_zero_right] at hl
  rw [h.right,hz,inner_zero_right] at hr
  exact ⟨hl,hr⟩

theorem Pair.metric [FiniteDimensional ℝ V] (h : Pair P x y) (hs : System H)
    (hp : MinimalProjection H P) (ha : A ∈ H) :
    ⟪A x,A x⟫ = ⟪A y,A y⟫ ∧ ⟪A x,A y⟫ = 0 := by
  obtain ⟨r,hr⟩ := (hp.across ha).conformal hs hp
  have hh := hr h.left h.left
  have hk := hr h.right h.right
  have hv := hr h.left h.right
  have he (v : V) (ho : P v = v) :
      (P * A + A * P - P * A * P - P * A * P) v = A v - P (A v) := by
    simp only [LinearMap.sub_apply,LinearMap.add_apply,mul_apply_eq_comp,ho]
    abel
  obtain ⟨hx,hy⟩ := h.parts hs ha
  have hc : ⟪A x,y⟫ = -⟪x,A y⟫ := hs.skew ha x y
  simp only [he x h.left,he y h.right,hx,hy,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (A x) y,real_inner_comm x (A y),
    real_inner_comm x y,real_inner_comm x (A x),hc,hs.diagonal ha,h.first,h.second,h.perp] at hh hk hv
  constructor <;> linarith only [hh,hk,hv]

end AncientKRF.Paper.Simons
end
