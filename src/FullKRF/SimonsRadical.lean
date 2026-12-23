import FullKRF.SimonsNormal

/-! # A nonzero stable family detects every direction by some Jacobi operator -/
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


def radical (U : Submodule ℝ 𝓡) : Submodule ℝ V where
  carrier := {x | ∀ R ∈ U, ∀ y, R x y = 0}
  zero_mem' := by intro R _ y; simp
  add_mem' := by
    intro a b ha hb R hr y
    rw [map_add,LinearMap.add_apply,ha _ hr,hb _ hr,zero_add]
  smul_mem' := by
    intro c a ha R hr y
    rw [map_smul,LinearMap.smul_apply,ha _ hr,smul_zero]

theorem Family.no_radical (h : Family H U) (hi : Irreducible H) (hne : U ≠ ⊥)
    (hx : x ≠ 0) : x ∉ radical U := by
  have hs : ∀ ⦃A⦄, A ∈ H → ∀ ⦃w⦄, w ∈ radical U → A w ∈ radical U := by
    intro A ha w hw R hr y
    ext z
    have he : act A R w y z = 0 := by rw [hw _ (h.stable ha hr) y,LinearMap.zero_apply]
    simpa only [act_eval,hw _ hr,LinearMap.zero_apply,map_zero,sub_zero,zero_sub,
      neg_eq_zero] using he
  intro he
  apply hne
  apply eq_bot_iff.mpr
  intro R hr
  change R = 0
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro z
  exact hi _ hs he hx y R hr z

theorem Family.double (h : Family H U) (hx : ∀ T ∈ U, ∀ a, T x a x = 0)
    (hr : R ∈ U) (hy : y ∈ orbit H x) (z : V) : R x y z = (2:ℝ) • R x z y := by
  obtain ⟨A,ha,rfl⟩ := hy
  have he := hx _ (h.stable ha hr) z
  have hh := h.good hr
  rw [act_eval,hx _ hr,hx _ hr,map_zero,sub_zero,zero_sub,hh.alt (A x) z,
    LinearMap.neg_apply] at he
  have hb := hh.cyclic x (A x) z
  rw [hh.alt (A x) z,hh.alt z x,LinearMap.neg_apply,LinearMap.neg_apply] at hb
  change R x (A x) z = (2:ℝ) • R x z (A x)
  rw [two_smul]
  linear_combination (norm := abel) hb + he

variable [FiniteDimensional ℝ V]

theorem Family.radical_of_zero (h : Family H U) (hx : ∀ T ∈ U, ∀ a, T x a x = 0) :
    x ∈ radical U := by
  intro R hr y
  have ht (p q : V) (hp : p ∈ orbit H x) (hq : q ∈ orbit H x) : R x p q = 0 := by
    have ha := h.double hx hr hp q
    have hb := h.double hx hr hq p
    apply (smul_eq_zero.mp (show (3:ℝ) • R x p q = 0 from ?_)).resolve_left (by norm_num)
    rw [show (3:ℝ) = 1+2 by norm_num,add_smul,one_smul,two_smul]
    rw [two_smul] at ha hb
    linear_combination (norm := abel) -ha - hb - hb
  obtain ⟨p,hp,q,hq,rfl⟩ := (orbit H x).exists_add_mem_mem_orthogonal y
  rw [map_add,(h.good hr).vanish (show q ∈ normal H x from hq),add_zero]
  ext z
  obtain ⟨a,ha,b,hb,rfl⟩ := (orbit H x).exists_add_mem_mem_orthogonal z
  rw [map_add,ht p a hp ha,h.double hx hr hp,(h.good hr).vanish (show b ∈ normal H x from hb),
    LinearMap.zero_apply,smul_zero,zero_add,LinearMap.zero_apply]

theorem Family.jacobi_nonzero (h : Family H U) (hi : Irreducible H) (hne : U ≠ ⊥)
    (hx : x ≠ 0) : ∃ R ∈ U, ∃ y, R x y x ≠ 0 := by
  by_contra! hz
  exact h.no_radical hi hne hx (h.radical_of_zero hz)


end AncientKRF.Paper.Simons
end
