import KRFRank.ConjugateLine

/-! # The common kernel of the operators with complex rank at most one -/
noncomputable section
open scoped ContDiff Topology
open Set Filter
namespace AncientKRF.Holonomy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

local notation "EndV" => V →L[ℝ] V
local notation "df" => fderiv ℝ
variable {L : Submodule ℝ (V →L[ℝ] V)} {d r : ℕ} {P Q : V → V}

local notation "Form" => V →L[ℝ] V →L[ℝ] ℝ
variable {G : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] V} {x u y : V}

open NormedSpace
variable {A B : V →L[ℝ] V}

def Invariant (L : Submodule ℝ EndV) (W : Submodule ℝ V) : Prop :=
  ∀ A ∈ L, ∀ v ∈ W, A v ∈ W

def Irreducible (L : Submodule ℝ EndV) : Prop :=
  ∀ W, Invariant L W → W = ⊥ ∨ W = ⊤

def lineKernel (L : Submodule ℝ EndV) (J : EndV) : Submodule ℝ V where
  carrier := {v | ∀ B ∈ L, LineRange J B → B v = 0}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun {x y} hx hy B hb hr => by rw [map_add,hx B hb hr,hy B hb hr,zero_add]
  smul_mem' := fun a _ hx B hb hr => by rw [map_smul,hx B hb hr,smul_zero]

theorem line_kernel_invariant (hl : CommutatorClosed L) (hj : ComplexLinear L J) :
    Invariant L (lineKernel L J) := by
  intro A ha u hu B hb hr
  change ∀ C ∈ L, LineRange J C → C u = 0 at hu
  obtain ⟨C,_,hc,hd⟩ := hr.variation hj hl ha hb
  have he := hd.clm_apply (hasDerivAt_const (0:ℝ) u)
  have ht : (fun t => C t u) = fun _ => 0 := funext fun t => hu _ (hc t).1 (hc t).2
  rw [ht,map_zero,add_zero] at he
  have hh := he.unique (hasDerivAt_const (0:ℝ) (0:V))
  change A (B u) - B (A u) = 0 at hh
  rw [hu B hb hr,map_zero,zero_sub,neg_eq_zero] at hh
  exact hh

theorem Irreducible.moves (hi : Irreducible L) (hl : CommutatorClosed L)
    (hj : ComplexLinear L J) (m : Hermitian G J)
    (hx : G x x = 1) (hy : G y y = 1) (hr : lineMap G J x y ∈ L) (hu : u ≠ 0) :
    ∃ B ∈ L, LineRange J B ∧ B u ≠ 0 := by
  by_contra! h
  have he : u ∈ lineKernel L J := h
  rcases hi _ (line_kernel_invariant hl hj) with he' | he'
  · rw [he',Submodule.mem_bot] at he
    exact hu he
  have hs : x ∈ lineKernel L J := by rw [he']; exact Submodule.mem_top
  have hh := hs _ hr (lineMap_range G J x y)
  rw [lineMap_apply,hx,m.symm (J x) x,m.skew_self,one_smul,zero_smul,add_zero] at hh
  rw [hh,map_zero] at hy
  exact zero_ne_one hy

end AncientKRF.Holonomy
end
