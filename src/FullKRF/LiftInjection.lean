import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-! # Injectivity on deck groups from compatible lifts on nested neighborhoods -/
noncomputable section
open Function Set Topology
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Atlas
set_option maxHeartbeats 650000
variable {A B D X Y M N : Type*} [Group A] [Group B]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]
  [TopologicalSpace M] [TopologicalSpace N] [MulAction A X] [MulAction B Y]
  {p : X → M} {q : Y → N}

theorem equivariant [PreconnectedSpace X] (hp : IsQuotientCoveringMap p A)
    (hq : IsQuotientCoveringMap q B) {F : X → Y} (hf : Continuous F) (hi : Injective F)
    (he : ∀ a : A, ∀ x, q (F (a • x)) = q (F x)) (x₀ : X) :
    ∃ σ : A →* B, Injective σ ∧ ∀ a x, F (a • x) = σ a • F x := by
  let := hp.isCancelSMul
  let := hq.isCancelSMul
  have h (a : A) : ∃ b : B, b • F x₀ = F (a • x₀) :=
    hq.apply_eq_iff_mem_orbit.mp (he a x₀)
  choose σ hσ using h
  have hm (a : A) (x : X) : F (a • x) = σ a • F x := by
    have h₁ : Continuous (fun z : X => F (a • z)) :=
      hf.comp (hp.continuous_const_smul a)
    have h₂ : Continuous (fun z : X => σ a • F z) :=
      (hq.continuous_const_smul (σ a)).comp hf
    exact congrFun (hq.isCoveringMap.eq_of_comp_eq h₁ h₂
      (funext fun z => (he a z).trans (hq.map_smul _).symm) x₀ (hσ a).symm) x
  have h1 : σ 1 = 1 := by
    apply IsCancelSMul.right_cancel _ _ (F x₀)
    rw [hσ,one_smul,one_smul]
  have hmul (a b : A) : σ (a*b) = σ a * σ b := by
    apply IsCancelSMul.right_cancel _ _ (F x₀)
    rw [hσ,mul_smul,hm a,mul_smul,hσ b]
  refine ⟨{ toFun := σ, map_one' := h1, map_mul' := hmul },?_,hm⟩
  intro a b hab
  apply IsCancelSMul.right_cancel _ _ x₀
  apply hi
  rw [hm,hm,show σ a = σ b from hab]

/-- Lift the comparison and then its inverse on a larger target.
Their composition equals the initial inclusion by uniqueness of lifting.
This avoids choosing short generators of the fundamental group. -/
theorem lifted_injection [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (hp : IsQuotientCoveringMap p A) (hq : IsQuotientCoveringMap q B)
    {Z : Type*} [TopologicalSpace Z] {π₀ : D → Z} (hc : IsCoveringMap π₀)
    {i : X → D} (hi : Continuous i) (hinj : Injective i)
    {f : X → N} (hf : Continuous f) {g : Y → Z} (hg : Continuous g)
    (he : ∀ a : A, ∀ x, f (a • x) = f x)
    (hinv : ∀ x y, q y = f x → g y = π₀ (i x))
    (x₀ : X) (y₀ : Y) (h₀ : q y₀ = f x₀) :
    ∃ (F : C(X,Y)) (σ : A →* B), F x₀ = y₀ ∧ q ∘ F = f ∧ Injective F ∧
      Injective σ ∧ ∀ a x, F (a • x) = σ a • F x := by
  obtain ⟨F,⟨hb,hl⟩,_⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨f,hf⟩ x₀ y₀ h₀
  obtain ⟨G,⟨hb',hl'⟩,_⟩ := hc.existsUnique_continuousMap_lifts
    ⟨g,hg⟩ y₀ (i x₀) (hinv x₀ y₀ h₀).symm
  have hid : G ∘ F = i := by
    apply hc.eq_of_comp_eq (G.continuous.comp F.continuous) hi _ x₀
    · exact (congrArg G hb).trans hb'
    exact funext fun x => (congrFun hl' (F x)).trans (hinv x (F x) (congrFun hl x))
  have hfinj : Injective F := by
    intro u v huv
    exact hinj ((congrFun hid u).symm.trans ((congrArg G huv).trans (congrFun hid v)))
  have hf' (a : A) (x : X) : q (F (a • x)) = q (F x) :=
    (congrFun hl (a • x)).trans ((he a x).trans (congrFun hl x).symm)
  obtain ⟨σ,hσ,hs⟩ := equivariant hp hq F.continuous hfinj hf' x₀
  exact ⟨F,σ,hb,hl,hfinj,hσ,hs⟩

end Atlas

end Paper
end AncientKRF
end
