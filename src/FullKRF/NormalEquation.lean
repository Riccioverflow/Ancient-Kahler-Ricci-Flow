import FullKRF.OrbitLimit
import FullKRF.NormalDirections

/-! # Exact secant equations for two symmetric Einstein tensors in the same normal slice -/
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


theorem Algebraic.sub (h : Algebraic B R) (k : Algebraic B T) : Algebraic B (R-T) := by
  refine ⟨fun x y => skew_sub (h.skew x y) (k.skew x y),?_,?_⟩
  · intro x y
    change R x y - T x y = -(R y x - T y x)
    rw [h.alt x y,k.alt x y]
    abel
  · intro x y z
    simp only [LinearMap.sub_apply]
    rw [sub_add_sub_comm,sub_add_sub_comm,h.bianchi,k.bianchi,sub_zero]

theorem SymmetricData.difference {c : ℝ} (h : SymmetricData B R c)
    (e : Module.Basis ι ℝ V) (k : SymmetricData B (R+T) c)
    (ho : ∀ X, Skew B X → innerForm e B T (deriv X R) = 0) :
    T ∈ directions e B R := by
  refine ⟨?_,?_,ho⟩
  · simpa only [add_sub_cancel_left] using k.toAlgebraic.sub h.toAlgebraic
  · intro x y
    have h₀ : ric x y (R+T) = ric x y R := (k.ricci x y).trans (h.ricci x y).symm
    rwa [map_add,add_eq_left] at h₀

theorem secant_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R T : Operator V} (h : Invariant R) {u : ℝ} (hu : u ≠ 0)
    (k : Invariant (R + u • T)) (x y : V) : remainderAt R T u x y = 0 := by
  have hz : deriv ((R+u • T) x y) (R+u • T) = 0 := deriv_zero_iff.mpr (k x y)
  have he : deriv (R x y) R = 0 := deriv_zero_iff.mpr (h x y)
  have hz' : u • remainderAt R T u x y = 0 := by
    rw [← actionMap_apply] at he
    simp only [← actionMap_apply,LinearMap.add_apply,LinearMap.smul_apply,
      map_add,map_smul,he,zero_add] at hz
    rw [← hz]
    simp only [remainderAt,← actionMap_apply,smul_add]
    abel
  exact (smul_eq_zero.mp hz').resolve_left hu

end Rigidity

end Paper
end AncientKRF
end
