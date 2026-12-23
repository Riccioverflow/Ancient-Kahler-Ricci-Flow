import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic

/-! # Counting disjoint index intervals for critical components -/
namespace AncientKRF.Soliton
open Finset
variable {ι : Type*} {S : Finset ι} {f : ι → ℝ} {a b w : ι → ℕ} {D : ℕ}

theorem sum_intervals (hi : Set.InjOn f ↑S)
    (ho : ∀ x ∈ S, ∀ y ∈ S, f x < f y → a x + w x ≤ a y)
    (hb : ∀ x ∈ S, a x + w x ≤ D) :
    ∑ x ∈ S, w x ≤ D := by
  classical
  induction S using Finset.strongInductionOn generalizing D with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨x,hx,hmax⟩ := S.exists_max_image f hne
    have hs := erase_subset x S
    have hu : ∑ i ∈ S.erase x, w i ≤ a x := by
      apply ih _ (erase_ssubset hx) (hi.mono hs)
        (fun i h j k => ho i (hs h) j (hs k))
      intro y hy
      exact ho y (hs hy) x hx ((hmax y (hs hy)).lt_of_ne fun he =>
        (mem_erase.mp hy).1 (hi (hs hy) hx he))
    rw [← sum_erase_add _ _ hx]
    exact (Nat.add_le_add_right hu _).trans (hb x hx)

theorem fill_intervals (hi : Set.InjOn f ↑S)
    (ho : ∀ x ∈ S, ∀ y ∈ S, f x < f y → a x + w x ≤ a y)
    (hb : ∀ x ∈ S, a x + w x + b x = D)
    (hc : D ≤ ∑ x ∈ S, w x) (x : ι) (hx : x ∈ S) :
    a x = ∑ i ∈ S with f i < f x, w i ∧ b x = ∑ i ∈ S with f x < f i, w i := by
  classical
  let L := S.filter fun i => f i < f x
  let U := S.filter fun i => f x < f i
  have hL : ∑ i ∈ L, w i ≤ a x := by
    have hl : L ⊆ S := filter_subset _ _
    exact sum_intervals (hi.mono hl) (fun i h j k => ho i (hl h) j (hl k))
      (fun i h => ho i (hl h) x hx (mem_filter.mp h).2)
  have hU : ∑ i ∈ U, w i ≤ b x := by
    have hu : U ⊆ S := filter_subset _ _
    have hi' : Set.InjOn (fun i => -f i) ↑U :=
      fun i h j k he => hi (hu h) (hu k) (neg_inj.mp he)
    have ho' (i) (h : i ∈ S) (j) (k : j ∈ S) (hl : -f i < -f j) :
        b i + w i ≤ b j := by
      have := ho j k i h (neg_lt_neg_iff.mp hl)
      have := hb i h
      have := hb j k
      omega
    exact sum_intervals hi' (fun i h j k => ho' i (hu h) j (hu k))
      (fun i h => ho' i (hu h) x hx (neg_lt_neg (mem_filter.mp h).2))
  have he : L ∪ U = S.erase x := by
    ext i
    simp only [L,U,mem_union,mem_filter,mem_erase]
    constructor
    · rintro (⟨h,hl⟩|⟨h,hl⟩) <;> exact ⟨by rintro rfl; exact lt_irrefl _ hl,h⟩
    rintro ⟨hn,h⟩
    exact (lt_or_gt_of_ne (fun e => hn (hi h hx e) : f i ≠ f x)).imp (fun e => ⟨h,e⟩)
      (fun e => ⟨h,e⟩)
  have hd : Disjoint L U := disjoint_left.mpr fun _ h k =>
    (mem_filter.mp h).2.not_gt (mem_filter.mp k).2
  rw [← sum_erase_add _ _ hx,← he,sum_union hd] at hc
  have := hb x hx
  change a x = ∑ i ∈ L, w i ∧ b x = ∑ i ∈ U, w i
  omega

end AncientKRF.Soliton
