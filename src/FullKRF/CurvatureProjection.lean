import FullKRF.CurvatureStable

/-! # A nonzero component of an isomorphism between products of irreducible curvature spaces -/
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


variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {S : Operator W} {f : V →ₗ[ℝ] W} {g : W →ₗ[ℝ] V}

structure Component (R : Operator V) (S : Operator W)
    (f : V →ₗ[ℝ] W) (g : W →ₗ[ℝ] V) : Prop where
  inputs : ∀ x y z, f (R x y z) = S (f x) (f y) (f z)
  output : ∀ a b z, f (R (g a) (g b) z) = S a b (f z)
  mixed : ∀ x b z, f (R x (g b) z) = S (f x) b (f z)

theorem Component.injective (h : Component R S f g) (hr : Simple R) (hf : f ≠ 0) :
    Function.Injective f := by
  have hw : Stable R (LinearMap.ker f) := by
    intro x y z hz
    rw [LinearMap.mem_ker,h.inputs,LinearMap.mem_ker.mp hz,map_zero]
  exact LinearMap.ker_eq_bot.mp ((hr _ hw).resolve_right
    (fun h₀ => hf (LinearMap.ker_eq_top.mp h₀)))

theorem Component.surjective (h : Component R S f g) (hs : Simple S) (hf : f ≠ 0) :
    Function.Surjective f := by
  have hw : Stable S (LinearMap.range f) := by
    rintro a b _ ⟨z,rfl⟩
    exact ⟨R (g a) (g b) z,h.output a b z⟩
  exact LinearMap.range_eq_top.mp ((hs _ hw).resolve_left
    (fun h₀ => hf (LinearMap.range_eq_bot.mp h₀)))

theorem Component.nonflat (h : Component R S f g) (hr : Simple R) (hf : f ≠ 0)
    (hn : R ≠ 0) : S ≠ 0 := by
  intro hz
  apply hn
  ext x y z
  apply h.injective hr hf
  rw [h.inputs,hz]
  simp

end Rigidity

end Paper
end AncientKRF
end
