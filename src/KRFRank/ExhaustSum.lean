import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-! # A negative contribution as large as all positive terms exhausts a vanishing sum -/
open Finset

namespace AncientKRF.Soliton

variable {X : Type*} {S : Finset X} {x y z : X} {D F : X → ℝ}

theorem sum_two [DecidableEq X] (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (D : X → ℝ) :
    ∑ p ∈ S, D p = D x + D y + ∑ p ∈ (S.erase x).erase y, D p := by
  rw [← Finset.add_sum_erase S D hx,← Finset.add_sum_erase (S.erase x) D
    (mem_erase.mpr ⟨hne.symm,hy⟩),add_assoc]

theorem exhaust_sum (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (hz : z ∈ S)
    (hzx : z ≠ x) (hzy : z ≠ y)
    (hs : ∑ p ∈ S, D p = 0) (hn : ∀ p ∈ S, p ≠ x → p ≠ y → D p < 0)
    (h : D x + D y + D z ≤ 0) :
    ∀ p ∈ S, p ≠ x → p ≠ y → p = z := by
  classical
  let R := (S.erase x).erase y
  have hz' : z ∈ R := mem_erase.mpr ⟨hzy,mem_erase.mpr ⟨hzx,hz⟩⟩
  intro p hp hpx hpy
  by_contra hpz
  have hp' : p ∈ R.erase z := mem_erase.mpr ⟨hpz,
    mem_erase.mpr ⟨hpy,mem_erase.mpr ⟨hpx,hp⟩⟩⟩
  have hl : ∑ u ∈ R.erase z, D u < 0 := by
    apply Finset.sum_neg (s := R.erase z) _ ⟨p,hp'⟩
    intro u hu
    obtain ⟨huy,hu⟩ := mem_erase.mp (mem_erase.mp hu).2
    obtain ⟨hux,hu⟩ := mem_erase.mp hu
    exact hn u hu hux huy
  rw [sum_two hx hy hne,← Finset.add_sum_erase R D hz',← add_assoc] at hs
  exact (add_neg_of_nonpos_of_neg h hl).ne hs

theorem common_value (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hs : ∑ p ∈ S, D p = 0) (hn : ∀ p ∈ S, p ≠ x → p ≠ y → D p < 0)
    (he : ∀ p ∈ S, p ≠ x → p ≠ y → F p ≠ 2 → D x + D y + D p ≤ 0) :
    ∃ t : ℝ, ∀ p ∈ S, p ≠ x → p ≠ y → F p = t := by
  by_cases h : ∃ z ∈ S, z ≠ x ∧ z ≠ y ∧ F z ≠ 2
  · obtain ⟨z,hz,hzx,hzy,hd⟩ := h
    have h₁ := exhaust_sum hx hy hne hz hzx hzy hs hn (he z hz hzx hzy hd)
    exact ⟨F z,fun p hp hpx hpy => congrArg F (h₁ p hp hpx hpy)⟩
  exact ⟨2,fun p hp hpx hpy => Classical.byContradiction fun hd => h ⟨p,hp,hpx,hpy,hd⟩⟩

end AncientKRF.Soliton
