import KRFRank.HeightWindow

/-! # Isolating a compact critical set using a single positive height increment -/
noncomputable section
open Set Filter Function
open scoped Topology

namespace AncientKRF.Soliton.Band
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X]


variable [CompactSpace X] {D : Orbit X} {S K : Set X}

theorem gap_at_boundary (hK : IsClosed K) (hi : S ⊆ interior K)
    (he : ∀ x, D.level 1 x = D.height x → D.atTime 1 x = x)
    (hs : ∀ x ∈ K, D.level 1 x = D.height x → x ∈ S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, (x ∈ K ∨ D.atTime 1 x ∈ K) →
      -δ ≤ D.height x → D.level 1 x ≤ δ → D.atTime 1 x ∈ interior K ∧ x ∈ interior K := by
  let R := D.atTime 1
  let bad := (K ∪ R ⁻¹' K) \ (R ⁻¹' interior K ∩ interior K)
  let gap := fun x => D.level 1 x - D.height x
  have hR : Continuous R := D.map_cont 1
  have hc : IsCompact bad := (hK.union (hK.preimage hR)).isCompact.diff
    ((isOpen_interior.preimage hR).inter isOpen_interior)
  have hp (x : X) (hx : x ∈ bad) : 0 < gap x := by
    apply sub_pos.mpr
    apply lt_of_le_of_ne (D.ge x 1)
    intro hh
    have hr : R x = x := he _ hh.symm
    have hk : x ∈ K := hx.1.elim id (fun h => hr ▸ (show R x ∈ K from h))
    have ht := hi (hs x hk hh.symm)
    exact hx.2 ⟨show R x ∈ _ from hr.symm ▸ ht,ht⟩
  have hl : ∃ b : ℝ, 0 < b ∧ ∀ x ∈ bad, b ≤ gap x := by
    rcases bad.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,fun x hx => False.elim (by rw [h] at hx; exact hx)⟩
    obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn h
      (show Continuous gap from (D.level_cont 1).sub D.value_cont).continuousOn
    exact ⟨gap x,hp _ hx,fun _ h => hm h⟩
  obtain ⟨b,hb,hl⟩ := hl
  refine ⟨b/3,by positivity,fun x hx ha hu => ?_⟩
  by_contra hn
  have h := hl x ⟨hx,hn⟩
  unfold gap at h
  linarith only [hb,h,ha,hu]

theorem build (hK : IsClosed K) (hi : S ⊆ interior K)
    (he : ∀ x, D.level 1 x = D.height x → D.atTime 1 x = x)
    (hs : ∀ x ∈ K, D.level 1 x = D.height x → x ∈ S)
    (hp : ∃ p ∈ S, D.height p = 0 ∧ ∀ n, D.atTime n p = p)
    {A : ℝ} (ha : 1 ≤ A) (hc : ∀ x ∈ K, |D.height x| ≤ A * (D.level 1 x - D.height x)) :
    ∃ W : Window D, W.region = K ∧ ∀ x ∈ W.safe, D.height x = 0 → x ∈ S := by
  obtain ⟨δ,hd,hu⟩ := gap_at_boundary hK hi he hs
  obtain ⟨p,hp,h₀,h₁⟩ := hp
  let W : Window D :=
    ⟨K,hK,δ,hd,A,ha,hc,
      fun x hx hl hr => ⟨interior_subset (hu x (Or.inl hx) hl hr).1,
        (hu x (Or.inl hx) hl hr).2⟩,
      fun x hx hl hr => interior_subset (hu x (Or.inr hx) hl (hr.trans hd.le)).2,
      p,interior_subset (hi hp),h₀,h₁⟩
  refine ⟨W,rfl,fun x hx hz => hs _ ?_ (le_antisymm ((hx 1).1.trans_eq hz.symm) (D.ge _ _))⟩
  · have hh := (hx 0).2
    rw [D.level_start,D.start,hz] at hh
    exact hh (neg_neg_of_pos hd)


end AncientKRF.Soliton.Band
end
