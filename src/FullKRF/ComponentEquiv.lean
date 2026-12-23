import FullKRF.NoFlatVector

/-! # Mixed curvature identifies the reverse component as the inverse -/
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
    {C : LinearMap.BilinForm ℝ W} {c d : ℝ}

theorem Component.rightInverse (h : Component R S f g) (hs : Simple S) (hf : f ≠ 0)
    (k : SymmetricData C S d) (hd : d ≠ 0) (hp : ∀ v, v ≠ 0 → 0 < C v v) :
    Function.RightInverse g f := by
  intro y
  apply sub_eq_zero.mp
  apply k.no_null hd hp
  intro x z
  obtain ⟨a,rfl⟩ := h.surjective hs hf x
  obtain ⟨b,rfl⟩ := h.surjective hs hf z
  rw [map_sub,LinearMap.sub_apply,← h.inputs,h.mixed,sub_self]

theorem Component.metric (h : Component R S f g) (hr : Simple R) (hs : Simple S) (hf : f ≠ 0)
    (k : SymmetricData C S d) (hd : d ≠ 0) (hp : ∀ v, v ≠ 0 → 0 < C v v)
    (hadj : ∀ x y, C (f x) y = B x (g y)) (x y : V) : C (f x) (f y) = B x y := by
  have hy : g (f y) = y := h.injective hr hf (h.rightInverse hs hf k hd hp (f y))
  rw [hadj,hy]

theorem Component.constant [Nontrivial V] (h : Component R S f g)
    (hr : Simple R) (hs : Simple S) (hf : f ≠ 0)
    (k : SymmetricData C S d) (a : SymmetricData B R c)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) (hi : ∀ x y, C (f x) (f y) = B x y) : c = d := by
  let e := LinearEquiv.ofBijective f ⟨h.injective hr hf,h.surjective hs hf⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  have he : e.conj (ricEnd R x x) = ricEnd S (f x) (f x) := by
    apply LinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := e.surjective w
    change e (ricEnd R x x (e.symm (e v))) = _
    rw [LinearEquiv.symm_apply_apply,ricEnd_apply R a.alt,ricEnd_apply S k.alt]
    exact h.inputs _ _ _
  have ht := trace_conj' (ricEnd R x x) e
  rw [he,k.ricci,a.ricci,hi] at ht
  exact mul_right_cancel₀ (hp x hx).ne' ht.symm

end Rigidity

end Paper
end AncientKRF
end
