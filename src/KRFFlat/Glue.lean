import KRFFlat.Continuation

/-! # The dependent version of continuation. -/
noncomputable section
open Set Filter Function
open scoped Topology
namespace AncientKRF.Flat

theorem glue {M : Type*} [TopologicalSpace M] [SimplyConnectedSpace M]
    [LocallyPathConnectedSpace M] {V : M → Type*}
    (U : M → Set M) (op : ∀ p, IsOpen (U p)) (self : ∀ p, p ∈ U p)
    (f : ∀ p, V p → ∀ y, V y)
    (bij : ∀ p x, x ∈ U p → Bijective (fun v => f p v x))
    (agree : ∀ p v q w x, x ∈ U p → x ∈ U q → f p v x = f q w x →
      ∀ᶠ y in 𝓝 x, f p v y = f q w y) (p : M) (v : V p) :
    ∃ S : ∀ x, V x, S p = v ∧ ∀ x, ∃ w, ∀ᶠ y in 𝓝 x, S y = f x w y := by
  let A : Sheets (Sigma.fst : (Σ x, V x) → M) V := {
    U := U, op := op, self := self
    sec := fun q w y => ⟨y,f q w y⟩
    proj := fun _ _ _ _ => rfl
    unique := by
      intro q x hx a b he
      exact (bij q x hx).1 (Sigma.mk.inj_iff.mp he |>.2 |> eq_of_heq)
    covers := by
      rintro q ⟨x,w⟩ hx
      obtain ⟨b,e⟩ := (bij q x hx).2 w
      exact ⟨b,congrArg (Sigma.mk x) e⟩
    agree := by
      intro q a r b x hq hr e
      have eq := agree q a r b x hq hr (eq_of_heq (Sigma.mk.inj e).2)
      exact eq.mono fun y hy => congrArg (Sigma.mk y) hy }
  obtain ⟨L,hp,hl⟩ := A.global p ⟨p,v⟩ rfl
  have pr (x : M) : (L x).1 = x := by
    obtain ⟨w,e⟩ := hl x
    exact congrArg Sigma.fst e.eq_of_nhds
  let S := fun x => (show V x from pr x ▸ (L x).2)
  have e (x : M) : (⟨x,S x⟩ : Σ y, V y) = L x := by
    unfold S
    generalize pr x = hx
    generalize L x = z at *
    cases z with
    | mk y b =>
      change y = x at hx
      subst x
      rfl
  refine ⟨S,eq_of_heq (Sigma.mk.inj ((e p).trans hp)).2,fun x => ?_⟩
  obtain ⟨w,h⟩ := hl x
  exact ⟨w, h.mono fun y hy => eq_of_heq (Sigma.mk.inj ((e y).trans hy)).2⟩

end AncientKRF.Flat
