import FullKRF.FormPower

/-! # Cancellation of the mixed second derivatives in the first variation of a period -/
noncomputable section
open Equiv
namespace AncientKRF
namespace Paper
namespace FormPower
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {l : ℕ}

open Function
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (α : W [⋀^ι]→ₗ[ℝ] ℝ)


/-- First variation of an alternating form evaluated on a frame. -/
def variation (u v : ι → W) := ∑ i, α (update u i (v i))

omit [Fintype ι] in
theorem exchange (u : ι → W) {i j : ι} (h : i ≠ j) (y z : W) :
    α (update (update u i y) j z) + α (update (update u j y) i z) = 0 := by
  have he : update (update u j y) i z = update (update u i y) j z ∘ Equiv.swap i j := by
    funext k
    by_cases hi : k = i
    · subst k
      simp
    by_cases hj : k = j
    · subst k
      simp [h,h.symm]
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hi hj]
    simp [hi,hj]
  rw [he]
  exact α.map_add_swap _ h

/-- In the divergence of the flux, the diagonal terms differentiate
the velocity. All off-diagonal terms occur in cancelling pairs. -/
theorem variation_sum (u : ι → W) (y : W) (v : ι → W)
    (B : ι → ι → W) (hB : ∀ i j, B i j = B j i) :
    ∑ i, variation α (update u i y) (update (B i) i (v i)) = variation α u v := by
  let f (i j : ι) := α (update (update u i y) j (update (B i) i (v i) j))
  have hf (i j : ι) : f i j + f j i = if j = i then
      α (update u i (v i)) + α (update u i (v i)) else 0 := by
    by_cases h : j = i
    · subst j
      simp [f]
    have h : j ≠ i := h
    unfold f
    rw [ite_eq_right h,update_of_ne h,update_of_ne h.symm,hB j i]
    exact exchange α u h.symm _ _
  let S := ∑ i, ∑ j, f i j
  have hh : S + S = variation α u v + variation α u v := by
    calc
      S + S = (∑ i, ∑ j, f i j) + ∑ i, ∑ j, f j i := congrArg (S + ·) Finset.sum_comm
      _ = ∑ i, ∑ j, (f i j + f j i) := by simp only [Finset.sum_add_distrib]
      _ = _ := by simp [hf,variation,Finset.sum_add_distrib]
  change S = _
  linarith only [hh]

end FormPower

end Paper
end AncientKRF
end
