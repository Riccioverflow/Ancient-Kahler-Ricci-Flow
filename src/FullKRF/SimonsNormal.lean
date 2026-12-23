import FullKRF.SimonsAction

/-! # Totally geodesic normal spaces and the subspace of tensors vanishing there -/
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


theorem System.normal_stable (h : System H) (ha : A ∈ H) (hx : A x = 0)
    (hy : y ∈ normal H x) : A y ∈ normal H x := by
  apply mem_normal.mpr
  intro B hb
  simpa only [hx,map_zero,inner_zero_left,zero_add] using h.differential hy ha hb

theorem Curvature.normal_stable (h : Curvature H R) (hs : System H)
    (ha : y ∈ normal H x) (hb : z ∈ normal H x) (hc : w ∈ normal H x) :
    R y z w ∈ normal H x := by
  apply hs.normal_stable (h.mem y z) _ hc
  have he := h.cyclic y z x
  rwa [h.vanish (hs.symm hb),h.vanish ha,LinearMap.zero_apply,LinearMap.zero_apply,
    add_zero,add_zero] at he

theorem Curvature.mixed (h : Curvature H R) (hs : System H)
    (ha : y ∈ normal H x) (hb : z ∈ (normal H x)ᗮ)
    {p q : V} (hp : p ∈ normal H x) (hq : q ∈ normal H x) :
    ⟪R y z p,q⟫ = 0 := by
  rw [h.swap]
  exact hb _ (h.normal_stable hs hp hq ha)

def Silent (R : 𝓡) (E : Submodule ℝ V) :=
  ∀ ⦃a⦄, a ∈ E → ∀ ⦃b⦄, b ∈ E → ∀ ⦃c⦄, c ∈ E → R a b c = 0

def kernelOn (U : Submodule ℝ 𝓡) (E : Submodule ℝ V) : Submodule ℝ 𝓡 where
  carrier := {R | R ∈ U ∧ Silent R E}
  zero_mem' := ⟨U.zero_mem,fun _ _ _ _ _ _ => rfl⟩
  add_mem' := by
    rintro P Q ⟨hp,hP⟩ ⟨hq,hQ⟩
    refine ⟨U.add_mem hp hq,?_⟩
    intro a ha b hb c hc
    simp only [LinearMap.add_apply,hP ha hb hc,hQ ha hb hc,zero_add]
  smul_mem' := by
    rintro r P ⟨hp,hP⟩
    refine ⟨U.smul_mem r hp,?_⟩
    intro a ha b hb c hc
    simp only [LinearMap.smul_apply,hP ha hb hc,smul_zero]

theorem Curvature.silent (h : Curvature H R) (hs : System H)
    (he : ∀ a ∈ normal H x, ∀ b ∈ normal H x, ∀ c ∈ normal H x, ∀ d ∈ normal H x,
      ⟪R a b c,d⟫ = 0) : Silent R (normal H x) := by
  intro a ha b hb c hc
  exact inner_self_eq_zero.mp (he a ha b hb c hc _ (h.normal_stable hs ha hb hc))


end AncientKRF.Paper.Simons
end
