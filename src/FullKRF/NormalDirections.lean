import FullKRF.OrbitSlice

/-! # The linear space of algebraic, Ricci flat, transverse variations -/
noncomputable section
namespace AncientKRF
namespace Paper
open LinearMap CurvatureTrace
namespace Rigidity

set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    {B : LinearMap.BilinForm ℝ V} {A D : Module.End ℝ V}
    {R T : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V}


def contraction (x y : V) : Operator V →ₗ[ℝ] Module.End ℝ V where
  toFun R := ricEnd R x y
  map_add' := by
    intro S T
    apply LinearMap.ext
    intro z
    change -(S x z y + T x z y) = -(S x z y) + -(T x z y)
    abel
  map_smul' := by
    intro a S
    apply LinearMap.ext
    intro z
    change -(a • S x z y) = a • -(S x z y)
    rw [smul_neg]

def ric (x y : V) : Operator V →ₗ[ℝ] ℝ := (trace ℝ V).comp (contraction x y)

theorem ric_eq (x y : V) (T : Operator V) :
    ric x y T = trace ℝ V (ricEnd T x y) := rfl

def directions (e : Module.Basis ι ℝ V) (B : LinearMap.BilinForm ℝ V)
    (R : Operator V) : Submodule ℝ (Operator V) where
  carrier := {T | Algebraic B T ∧ (∀ x y, ric x y T = 0) ∧
    ∀ X, Skew B X → innerForm e B T (deriv X R) = 0}
  zero_mem' := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · intro x y u v
      simp
    all_goals intros; simp
  add_mem' := by
    rintro S T ⟨hs,rs,os⟩ ⟨ht,rt,ot⟩
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · intro x y
      exact (generators B).add_mem (hs.skew x y) (ht.skew x y)
    · intro x y
      change S x y + T x y = -(S y x + T y x)
      rw [hs.alt x y,ht.alt x y]
      abel
    · intro x y z
      simp only [LinearMap.add_apply]
      calc
        _ = (S x y z + S y z x + S z x y) + (T x y z + T y z x + T z x y) := by abel
        _ = 0 := by rw [hs.bianchi,ht.bianchi,zero_add]
    · intro x y
      rw [map_add,rs,rt,zero_add]
    · intro X hX
      rw [map_add,LinearMap.add_apply,os X hX,ot X hX,zero_add]
  smul_mem' := by
    rintro a T ⟨ht,rt,ot⟩
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · intro x y
      exact (generators B).smul_mem a (ht.skew x y)
    · intro x y
      change a • T x y = -(a • T y x)
      rw [ht.alt x y,smul_neg]
    · intro x y z
      simp only [LinearMap.smul_apply,← smul_add,ht.bianchi,smul_zero]
    · intro x y
      rw [map_smul,rt,smul_zero]
    · intro X hX
      rw [map_smul,LinearMap.smul_apply,ot X hX,smul_zero]

end Rigidity

end Paper
end AncientKRF
end
