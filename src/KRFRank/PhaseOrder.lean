import KRFRank.SupportedOrder

/-! # Matching lower eigenvalues in each rotation class by Hall's theorem -/
noncomputable section
namespace AncientKRF.Soliton
open Finset Module
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {a b u v : ι → ℝ}

def phasePart (u : ι → ℝ) (z : ℝ) (c : ι → ℝ) : ι → ℝ :=
  fun i => if u i = z then c i else 0

theorem phase_order
    (hu : ∀ c z, L (phasePart u z c) = phasePart v z (L c))
    (hn : ∀ c, ∑ j, (L c j)^2 = ∑ i, (c i)^2)
    (hl : ∀ c, c ≠ 0 → ∑ j, b j * (L c j)^2 < ∑ i, a i * (c i)^2) :
    ∃ ρ : Equiv.Perm ι, ∀ i, v (ρ i) = u i ∧ b (ρ i) < a i := by
  let T (i : ι) := univ.filter fun j => v j = u i ∧ b j < a i
  have hh (S : Finset ι) : S.card ≤ (S.biUnion T).card := by
    apply supported_card_le (L := L)
    intro c hc hz
    by_contra h
    have he : ∃ i, c i ≠ 0 := by
      by_contra! ha
      exact h (funext ha)
    obtain ⟨k,hk⟩ := he
    let A := univ.filter fun i => c i ≠ 0
    obtain ⟨i,hi,hm⟩ := A.exists_max_image a ⟨k,mem_filter.mpr ⟨mem_univ k,hk⟩⟩
    have hi' := (mem_filter.mp hi).2
    let d := phasePart u (u i) c
    have hd : d ≠ 0 := by
      intro hd'
      exact hi' (by simpa [d,phasePart] using congrFun hd' i)
    have hs (j) (hj : d j ≠ 0) : a j ≤ a i := by
      apply hm
      exact mem_filter.mpr ⟨mem_univ _,fun h' => hj (by simp [d,phasePart,h'])⟩
    obtain ⟨j,hj,hb⟩ := lower_image hn hl d (a i) hd hs
    apply hj
    unfold d
    rw [hu,phasePart]
    split
    · next h₁ => exact hz j (mem_biUnion.mpr ⟨i,hc i hi',mem_filter.mpr
        ⟨mem_univ _,h₁,hb⟩⟩)
    rfl
  obtain ⟨ρ,hρ,hr⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hh
  exact ⟨Equiv.ofBijective ρ ((Fintype.bijective_iff_injective_and_card ρ).mpr ⟨hρ,rfl⟩),
    fun i => (mem_filter.mp (hr i)).2⟩

end AncientKRF.Soliton
end
