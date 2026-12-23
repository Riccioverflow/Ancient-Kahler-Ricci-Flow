import KRFRank.FixedGeodesic

/-! # A separation lemma on a connected component of a fixed locus -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF.Soliton

theorem avoid_closed_part {X : Type*} [TopologicalSpace X] {S C : Set X}
    (hc : IsPreconnected C) (hs : IsClosed S) {p : X} (hp : p ∈ C) (hn : p ∉ S)
    (h : ∀ x ∈ C, x ∈ S → ∀ᶠ y in 𝓝 x, y ∈ C → y ∈ S) : ∀ x ∈ C, x ∉ S := by
  let V := interior {y | y ∈ C → y ∈ S}
  have hh (x : X) (hx : x ∈ C) (h₁ : x ∈ S) : x ∈ V :=
    mem_interior_iff_mem_nhds.mpr (h x hx h₁)
  have ht : C ⊆ V ∪ Sᶜ := fun x hx => or_iff_not_imp_right.mpr fun hn =>
    hh x hx (not_not.mp hn)
  intro x hx h₁
  obtain ⟨y,hy,hv,hy'⟩ := hc V Sᶜ isOpen_interior hs.isOpen_compl ht
    ⟨x,hx,hh x hx h₁⟩ ⟨p,hp,hn⟩
  exact hy' (interior_subset hv hy)

theorem exclude_slow_part {X : Type*} [TopologicalSpace X] [T2Space X]
    {A B C : Set X} (hc : IsPreconnected C) (ha : IsClosed A)
    (hb : B.Finite) {p : X} (hp : p ∈ C) (hp' : p ∈ B)
    (hi : ∀ x ∈ B, ∀ᶠ y in 𝓝 x, y ∈ A → y = x)
    (h : ∀ x ∈ C, x ∈ A → x ∉ B → ∀ᶠ y in 𝓝 x, y ∈ C → y ∈ A) :
    ∀ x ∈ C, x ∈ A → x ∈ B := by
  have hs : IsClosed (A \ B) := by
    apply isClosed_of_closure_subset
    intro x hx
    have hx' := closure_minimal (sdiff_subset : A \ B ⊆ A) ha hx
    refine ⟨hx',fun h₁ => ?_⟩
    obtain ⟨y,hy,h₂⟩ := (mem_closure_iff_nhds.mp hx) _ (hi x h₁)
    have he : y = x := hy h₂.1
    exact h₂.2 (he.symm ▸ h₁)
  have hh (x : X) (hx : x ∈ C) (h₁ : x ∈ A \ B) :
      ∀ᶠ y in 𝓝 x, y ∈ C → y ∈ A \ B := by
    filter_upwards [h x hx h₁.1 h₁.2,hb.isClosed.isOpen_compl.mem_nhds h₁.2] with y h₂ hy
    exact fun h₃ => ⟨h₂ h₃,hy⟩
  intro x hx hx'
  exact Classical.byContradiction fun hn =>
    avoid_closed_part hc hs hp (fun h => h.2 hp') hh x hx ⟨hx',hn⟩

end AncientKRF.Soliton
end
