import FullKRF.LimitBlock

/-! # Distinct positive source factors project to distinct target factors -/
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


namespace Block

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    {P : Block V} {Q : Block W} {D : Block X}

theorem Projection.exclude (d : Projection P Q) (b : Projection D Q)
    (h : P.scalar ≠ 0) (hf : d.f ≠ 0)
    (hz : ∀ x y z, Q.R (d.f x) (b.f y) z = 0) : b.f = 0 := by
  apply LinearMap.ext
  intro y
  apply Q.data.no_null (d.target h hf) Q.pos
  intro u z
  obtain ⟨x,rfl⟩ := d.identity.surjective (Q.simple (d.target h hf)) hf u
  exact hz x y z

variable {I J : Type*} {E : I → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, Nontrivial (E i)]
    {F : J → Type*} [∀ j, AddCommGroup (F j)] [∀ j, Module ℝ (F j)]
    (A : ∀ i, Block (E i)) (B : ∀ j, Block (F j))

theorem select (d : ∀ i j, Projection (A i) (B j))
    (hex : ∀ i, (A i).scalar ≠ 0 → ∃ j, (d i j).f ≠ 0)
    (hz : ∀ i k, i ≠ k → ∀ j x y z, (B j).R ((d i j).f x) ((d k j).f y) z = 0) :
    ∃ f : {i // (A i).scalar ≠ 0} → J, Function.Injective f ∧
      ∀ i : {i // (A i).scalar ≠ 0}, (d i (f i)).f ≠ 0 ∧ (A i).scalar = (B (f i)).scalar := by
  choose f hf using fun i : {i // (A i).scalar ≠ 0} => hex i i.property
  refine ⟨f,?_,fun i => ⟨hf i,(d i (f i)).scalar_eq i.property (hf i)⟩⟩
  intro i k he
  apply Subtype.ext
  by_contra hne
  have hk := hf k
  rw [← he] at hk
  exact hk ((d i (f i)).exclude (d k (f i)) i.property (hf i) (hz i k hne (f i)))

end Block

end Rigidity

end Paper
end AncientKRF
end
