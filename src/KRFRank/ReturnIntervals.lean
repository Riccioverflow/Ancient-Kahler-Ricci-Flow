import KRFRank.IndexIntervals
import KRFRank.ReturnCancellation

/-! # The ordered intervals of a fixed component determine its signed return counts -/
noncomputable section
namespace AncientKRF.Soliton
open Finset
variable {ι α : Type*} [Fintype α]

structure OrderedCounts (S : Finset ι) (f : ι → ℝ) (k : ι → ℕ)
    (a : ι → α → ℝ) (t : ℝ) (D : ℕ) : Prop where
  inj : Set.InjOn f ↑S
  order : ∀ x ∈ S, ∀ y ∈ S, f x < f y →
    fallingCount (a x) t + 2*k x ≤ fallingCount (a y) t
  dim : ∀ x ∈ S, fallingCount (a x) t + 2*k x + risingCount (a x) t = D
  cover : D ≤ ∑ i ∈ S, 2*k i

theorem sum_return_intervals (S : Finset ι) (f : ι → ℝ) (k : ι → ℕ) (a : ι → α → ℝ)
    (C : ℝ → ι → Finset ι)
    (hs : ∀ t x, C t x ⊆ S) (hr : ∀ t x, x ∈ S → x ∈ C t x)
    (he : ∀ t x y, y ∈ C t x → x ∈ C t y)
    (ho : ∀ t x, x ∈ S → ∃ D, OrderedCounts (C t x) f k a t D) :
    ∑ x ∈ S, (k x:ℝ) * ∑ i, a x i = 0 := by
  classical
  apply return_cancellation
  intro t
  refine ⟨fun x y => y ∈ C t x ∧ f x < f y,fun x hx => ?_⟩
  obtain ⟨D,h⟩ := ho t x hx
  have hv := fill_intervals (a := fun i => fallingCount (a i) t) (w := fun i => 2*k i)
    (b := fun i => risingCount (a i) t) h.inj h.order h.dim h.cover x (hr t x hx)
  refine ⟨hv.2.trans (sum_congr ?_ (fun _ _ => rfl)),hv.1.trans (sum_congr ?_ (fun _ _ => rfl))⟩
  · ext y
    simp only [mem_filter]
    exact ⟨fun h => ⟨hs t x h.1,h⟩,And.right⟩
  ext y
  simp only [mem_filter]
  exact ⟨fun h => ⟨hs t x h.1,he t _ _ h.1,h.2⟩,fun h => ⟨he t _ _ h.2.1,h.2.2⟩⟩

end AncientKRF.Soliton
end
