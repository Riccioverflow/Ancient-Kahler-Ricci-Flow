import KRFRank.HeightTail

/-! # A compact neighborhood of the constrained sublevel -/
noncomputable section
open Set Filter Function
open scoped Topology

namespace AncientKRF.Soliton.Band
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X]

variable {D E : Orbit X} {ρ : ℝ} {z : X × X} {n m : ℕ}

namespace Window
variable (W : Window D) (V : Window E)


def firstCost (D E : Orbit X) (H : X × X → ℝ) (ε : ℝ) (m : ℕ) (z : X × X) :=
  H z - ε * total D E m z

theorem first_cont {H : X × X → ℝ} {O : Set (X × X)} (hH : ContinuousOn H O)
    (D E : Orbit X) (ε : ℝ) (m : ℕ) : ContinuousOn (firstCost D E H ε m) O :=
  hH.sub (continuousOn_const.mul (total_cont D E m).continuousOn)

theorem near_of_low {H : X × X → ℝ} {ε B L : ℝ} (hε : 0 < ε)
    (hr : ρ ≤ W.width V) (hm : B - L < m * (ε * ρ))
    (hz : z ∈ W.safe ×ˢ V.safe) (hl : L ≤ H z) (hb : firstCost D E H ε m z ≤ B) :
    shift D E m z ∈ W.near ρ ×ˢ V.near ρ := by
  have hh : -ρ < D.level m z.1 ∧ -ρ < E.level m z.2 := by
    have h₁ := W.safe_price hz.1 m
    have h₂ := V.safe_price hz.2 m
    have hu : D.price m z.1 ≤ m * D.level m z.1 := D.upper _ _
    have hv : E.price m z.2 ≤ m * E.level m z.2 := E.upper _ _
    unfold firstCost total at hb
    constructor
    · by_contra! hn
      have ht := hu.trans (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg m))
      linarith only [hb,hl,hm,mul_le_mul_of_nonneg_left ht hε.le,
        mul_nonpos_of_nonneg_of_nonpos hε.le h₂]
    by_contra! hn
    have ht := hv.trans (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg m))
    linarith only [hb,hl,hm,mul_le_mul_of_nonneg_left ht hε.le,
      mul_nonpos_of_nonneg_of_nonpos hε.le h₁]
  have h₁ := (neg_le_neg (le_min_iff.mp hr).1).trans_lt hh.1
  have h₂ := (neg_le_neg (le_min_iff.mp hr).2).trans_lt hh.2
  exact ⟨⟨W.safe_interior hz.1 _ h₁,hh.1⟩,⟨V.safe_interior hz.2 _ h₂,hh.2⟩⟩

variable [CompactSpace X] [T2Space X]

theorem first_minimum {H : X × X → ℝ} {ε : ℝ} {O : Set (X × X)} (ho : IsOpen O)
    (hs : W.safe ×ˢ V.safe ⊆ O) (hH : ContinuousOn H O)
    (hε : 0 < ε) (hρ : 0 < ρ) (hr : ρ ≤ W.width V) :
    ∃ (m : ℕ) (z : X × X) (K : Set (X × X)), IsCompact K ∧ K ⊆ O ∧
      (∀ y ∈ K, shift D E m y ∈ W.near ρ ×ˢ V.near ρ) ∧ z ∈ K ∧ z ∈ W.safe ×ˢ V.safe ∧
      IsMinOn (firstCost D E H ε m) (W.safe ×ˢ V.safe) z ∧
      ∀ y ∈ W.safe ×ˢ V.safe, firstCost D E H ε m y ≤ firstCost D E H ε m z + 1 →
        y ∈ interior K := by
  let S := W.safe ×ˢ V.safe
  have hc : IsCompact S := W.safe_closed.isCompact.prod V.safe_closed.isCompact
  obtain ⟨x,hx,h₁⟩ := W.base
  obtain ⟨y,hy,h₂⟩ := V.base
  have hxy : (x,y) ∈ S := ⟨hx,hy⟩
  obtain ⟨L,hL⟩ := hc.bddBelow_image (hH.mono hs)
  obtain ⟨m,hm⟩ := exists_nat_gt ((H (x,y) + 1 - L) / (ε*ρ))
  have hm' := (div_lt_iff₀ (mul_pos hε hρ)).mp hm
  let F := firstCost D E H ε m
  have hf : ContinuousOn F S := (first_cont hH D E ε m).mono hs
  obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn ⟨(x,y),hxy⟩ hf
  have hz' : F z ≤ H (x,y) := by
    have he : F (x,y) = H (x,y) := by simp [F,firstCost,total,h₁,h₂]
    exact (hmin hxy).trans_eq he
  let R := {p : S | F p ≤ F z + 1}
  have hR : IsCompact R := by
    let : CompactSpace S := isCompact_iff_compactSpace.mp hc
    exact (isClosed_le (continuousOn_iff_continuous_domRestrict.mp hf)
      (continuous_const (y := F z + 1))).isCompact
  let A := Subtype.val '' R
  have hA : IsCompact A := hR.image continuous_subtype_val
  let U := O ∩ shift D E m ⁻¹' (W.near ρ ×ˢ V.near ρ)
  have hU : IsOpen U := ho.inter (((W.near_open _).prod (V.near_open _)).preimage
    (shift_cont D E m))
  have hsub : A ⊆ U := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨hs p.property,W.near_of_low V hε hr hm' p.property (hL (mem_image_of_mem H p.property))
      (le_trans (show F p ≤ F z + 1 from hp) (add_le_add_left hz' 1))⟩
  obtain ⟨Y,hY,hAY,hYU,hK⟩ := exists_open_between_and_isCompact_closure hA hU hsub
  have hi (p) (hp : p ∈ S) (hb : F p ≤ F z + 1) : p ∈ interior (closure Y) :=
    interior_maximal subset_closure hY (hAY ⟨⟨p,hp⟩,hb,rfl⟩)
  exact ⟨m,z,closure Y,hK,fun _ h => (hYU h).1,fun _ h => (hYU h).2,
    interior_subset (hi z hz (by linarith)),hz,hmin,hi⟩


end Window
end AncientKRF.Soliton.Band
end
