import KRFRank.NewtonPair

/-! # A real spectrum of size six counted with complex multiplicities -/
noncomputable section
namespace AncientKRF.Soliton.Newton
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open Finset

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a b c : ℝ} {s : ℕ → ℝ}

def ThreeValues (d : ι → ℝ) (a b c : ℝ) : Prop :=
  ∀ F : ℝ → ℝ, ∑ i, F (d i) = 2 * (F a + F b + F c)

theorem Paired.three_values (h : Paired d univ) (hn : Fintype.card ι = 6) :
    ∃ a b c, ThreeValues d a b c := by
  classical
  have h₀ : (univ : Finset ι).card = 6 := card_univ.trans hn
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ : Finset ι).card by omega)
  obtain ⟨j,hj,hji⟩ := h.other hi
  have h₁ := h.erase hi hj hji
  have ht₁ : ((univ.erase i).erase j).card = 4 := by
    rw [card_erase_of_mem hj,card_erase_of_mem hi,h₀]
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((univ.erase i).erase j).card by omega)
  obtain ⟨l,hl,hlk⟩ := h₁.other hk
  have h₂ := h₁.erase hk hl hlk
  have ht₂ : ((((univ.erase i).erase j).erase k).erase l).card = 2 := by
    rw [card_erase_of_mem hl,card_erase_of_mem hk,ht₁]
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < ((((univ.erase i).erase j).erase k).erase l).card by omega)
  obtain ⟨n,hh,hnm⟩ := h₂.other hm
  have ht₃ : ((((((univ.erase i).erase j).erase k).erase l).erase m).erase n) = ∅ := by
    rw [← card_eq_zero,card_erase_of_mem hh,card_erase_of_mem hm,ht₂]
  refine ⟨d i,d k,d m,fun F => ?_⟩
  rw [← sum_erase_add _ _ hi,← sum_erase_add _ _ hj,← sum_erase_add _ _ hk,
    ← sum_erase_add _ _ hl,← sum_erase_add _ _ hm,← sum_erase_add _ _ hh,ht₃,sum_empty,
    hji,hlk,hnm]
  ring

theorem ThreeValues.product (h : ThreeValues d a b c) (ht : TraceLaw d s) :
    s 3 = a*b*c := by
  have he (k : ℕ) := (h (fun x => x * remove s x k)).symm.trans (ht.step k)
  have h₁ : s 1 = a+b+c := by
    have hu := he 0
    norm_num [remove,ht.first] at hu
    linarith only [hu]
  have h₂ : s 2 = a*b+b*c+c*a := by
    have hu := he 1
    norm_num [remove,ht.first,h₁] at hu
    linarith only [hu]
  have hu := he 2
  norm_num [remove,ht.first,h₁,h₂] at hu
  linarith only [hu]

theorem ThreeValues.count (h : ThreeValues d a b c) (t : ℝ) :
    (univ.filter (fun i => d i = t)).card =
      (if a = t then 2 else 0) + (if b = t then 2 else 0) + (if c = t then 2 else 0) := by
  have he := h (fun x => if x = t then 1 else 0)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at he
  apply Nat.cast_injective (R := ℝ)
  rw [he]
  push_cast
  split_ifs <;> norm_num

theorem ThreeValues.mem (h : ThreeValues d a b c) (i : ι) :
    d i = a ∨ d i = b ∨ d i = c := by
  have hh := h.count (d i)
  have hp := Finset.card_pos.mpr (show (univ.filter (fun j => d j = d i)).Nonempty from
    ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  by_contra! hn
  rw [ite_eq_right hn.1.symm,ite_eq_right hn.2.1.symm,ite_eq_right hn.2.2.symm] at hh
  omega

end AncientKRF.Soliton.Newton
end
