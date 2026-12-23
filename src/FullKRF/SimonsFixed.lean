import FullKRF.SimonsTensors

/-! # Propagation of pointwise stabilizers by irreducibility -/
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


def fixedDirections (H : Submodule ℝ EndV) (U : Submodule ℝ 𝓡) : Submodule ℝ V where
  carrier := {x | ∀ T : 𝓡, Curvature H T → ∀ y, ∀ R ∈ U, act (T x y) R = 0}
  zero_mem' := by
    intro T _ y R _
    ext a b c
    simp [act_eval]
  add_mem' := by
    intro x y hx hy T ht z R hr
    rw [map_add,LinearMap.add_apply,act_add_left,hx _ ht _ _ hr,hy _ ht _ _ hr,zero_add]
  smul_mem' := by
    intro r x hx T ht z R hr
    rw [map_smul,LinearMap.smul_apply,act_smul_left,hx _ ht _ _ hr,smul_zero]

theorem act_zero (A : EndV) : act A 0 = 0 := by
  ext x y z
  simp [act_eval]

theorem Family.fixed_stable (h : Family H U) (hs : System H)
    (ha : A ∈ H) (hx : x ∈ fixedDirections H U) : A x ∈ fixedDirections H U := by
  intro T ht y R hr
  have h₁ : Curvature H (act A T) := hs.family.good (hs.family.stable ha ht)
  have h₂ : A * T x y - T x y * A =
      act A T x y + T (A x) y + T x (A y) := by
    change _ = A * T x y - T x y * A - T (A x) y - T x (A y) + T (A x) y + T x (A y)
    abel
  have he := act_comm A (T x y) R
  rw [hx _ ht y R hr,act_zero,hx _ ht y _ (h.stable ha hr),h₂,act_add_left,act_add_left,
    hx _ h₁ _ _ hr,hx _ ht _ _ hr,zero_add,add_zero,sub_zero] at he
  exact he

theorem Family.global (h : Family H U) (hs : System H) (hi : Irreducible H)
    (hx : x ∈ fixedDirections H U) (hn : x ≠ 0) (ht : Curvature H T)
    (hr : R ∈ U) (a b : V) : act (T a b) R = 0 :=
  hi (fixedDirections H U) (fun _ ha _ hw => h.fixed_stable hs ha hw) hx hn a T ht b R hr


end AncientKRF.Paper.Simons
end
