import FullKRF.SimonsDrop
import FullKRF.SimonsFixed
import FullKRF.SimonsSkew

/-! # Infinitesimal Simons theorem for irreducible nontransitive curvature systems -/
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

def InvariantFamily (H : Submodule ℝ EndV) (U : Submodule ℝ 𝓡) : Prop :=
  ∀ T : 𝓡, Curvature H T → ∀ R ∈ U, ∀ x y, act (T x y) R = 0

omit [FiniteDimensional ℝ V] in
theorem System.orthogonal_orbit (ha : A ∈ H) (x : V) :
    A x ∈ (normal H x)ᗮ := by
  intro y hy
  rw [real_inner_comm]
  exact mem_normal.mp hy _ ha

theorem Family.induction_step (h : Family H U) (hs : System H)
    (hi : Irreducible H) (hn : Nontransitive H)
    (ih : ∀ W : Submodule ℝ 𝓡, W < U → Family H W → InvariantFamily H W) :
    InvariantFamily H U := by
  by_cases h₀ : U = ⊥
  · intro T _ R hr x y
    rw [h₀,Submodule.mem_bot] at hr
    rw [hr,act_zero]
  obtain ⟨x,z,d,hx,hz,hw,hl,hr⟩ := h.two_drops hs hi h₀ hn
  have hv {v : V} {T R : 𝓡} {A : EndV} (he : x ∈ normal H v) (hk : kernelOn U (normal H v) < U)
      (ht : Curvature H T) (hu : R ∈ U) (ha : A ∈ H) : act (T x (A v)) R = 0 := by
    apply act_twice hs (ht.mem _ _)
    exact ih _ hk (h.restrict_kernel hs v) T ht _
      (h.mixed hs hu ht he (System.orthogonal_orbit ha v)) x (A v)
  have hf : x ∈ fixedDirections H U := by
    intro P hp y Q hq
    obtain ⟨a,ha,b,hb,rfl⟩ := (orbit H x).exists_add_mem_mem_orthogonal y
    rw [map_add,hp.vanish (show b ∈ normal H x from hb),add_zero]
    obtain ⟨L,hL,rfl⟩ := ha
    change act (P x (L x)) Q = 0
    have he : L x = L (x-d • z) + d • L z := by rw [map_sub,map_smul,sub_add_cancel]
    rw [he,map_add,map_smul,act_add_left,act_smul_left,hv hw hr hp hq hL,
      hv hz hl hp hq hL,smul_zero,zero_add]
  exact fun _ ht _ hu => h.global hs hi hf hx ht hu

theorem Family.invariant (h : Family H U) (hs : System H)
    (hi : Irreducible H) (hn : Nontransitive H) : InvariantFamily H U := by
  suffices ∀ n : ℕ, ∀ W : Submodule ℝ 𝓡, Module.finrank ℝ W = n → Family H W →
      InvariantFamily H W from this _ U rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hw hh
    apply hh.induction_step hs hi hn
    intro D hd hD
    exact ih _ ((Submodule.finrank_lt_finrank_of_lt hd).trans_eq hw) D rfl hD

theorem invariance (h : System H) (hi : Irreducible H) (hn : Nontransitive H)
    (ht : Curvature H T) (hr : Curvature H R) (x y : V) : Fixes R (T x y) :=
  act_eq_zero.mp (h.family.invariant h hi hn T ht R hr x y)

theorem symmetric (h : System H) (hi : Irreducible H) (hn : Nontransitive H)
    (hr : Curvature H R) : Invariant R :=
  fun x y => invariance h hi hn hr hr x y

end AncientKRF.Paper.Simons
end
