import FullKRF.SimonsSquare
import FullKRF.SimonsJacobi

/-! # Least nonzero ranges of the symmetric endomorphisms -/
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

structure Least (H : Submodule ℝ EndV) (P : EndV) : Prop where
  good : Jordan H P
  nonzero : P ≠ 0
  small : ∀ A : EndV, Jordan H A → LinearMap.range A < LinearMap.range P → A = 0

theorem Least.zero (h : Least H P) (ha : Jordan H A)
    (hle : LinearMap.range A ≤ LinearMap.range P)
    (hx : x ≠ 0) (hm : x ∈ LinearMap.range P) (hz : A x = 0) : A = 0 := by
  refine h.small A ha (lt_of_le_not_ge hle fun he => ?_)
  obtain ⟨v,hv⟩ := he hm
  have hh : ⟪x,x⟫ = 0 := by
    calc
      _ = ⟪A v,x⟫ := by rw [hv]
      _ = 0 := by rw [ha.symm,hz,inner_zero_right]
  exact hx (inner_self_eq_zero.mp hh)

variable [FiniteDimensional ℝ V]

theorem least_of_nonzero (h : Jordan H A) (ha : A ≠ 0) : ∃ P, Least H P := by
  classical
  let S (n : ℕ) := ∃ P : EndV, Jordan H P ∧ P ≠ 0 ∧ Module.finrank ℝ (LinearMap.range P) = n
  have hs : ∃ n, S n := ⟨_,A,h,ha,rfl⟩
  obtain ⟨P,hp,hn,he⟩ := Nat.find_spec hs
  refine ⟨P,hp,hn,fun B hb hB => ?_⟩
  by_contra hz
  have hl := Nat.find_min' hs (show S (Module.finrank ℝ (LinearMap.range B)) from
    ⟨B,hb,hz,rfl⟩)
  exact (Submodule.finrank_lt_finrank_of_lt hB).not_ge (he.trans_le hl)

theorem Jordan.eigen (ha : Jordan H A) (hn : A ≠ 0) :
    ∃ (x : V) (r : ℝ), A x = r • x ∧ x ≠ 0 ∧ r ≠ 0 ∧ x ∈ LinearMap.range A := by
  obtain ⟨y,hy⟩ : ∃ y, A y ≠ 0 := by
    by_contra! he
    exact hn (LinearMap.ext he)
  obtain ⟨x,r,_,he,_,hx⟩ := joint_vector ha.symm ha.symm (Commute.refl A) hy
  have hr : r ≠ 0 := fun hh => hx (by rw [he,hh,zero_smul])
  exact ⟨x,r,he,fun hh => hx (by rw [hh,map_zero]),hr,
    r⁻¹ • x,by rw [map_smul,he,inv_smul_smul₀ hr]⟩

end AncientKRF.Paper.Simons
end
