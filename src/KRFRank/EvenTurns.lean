import KRFRank.NewtonPair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Integer turns counted with even multiplicity -/
noncomputable section
open Finset
namespace AncientKRF.Soliton
set_option maxHeartbeats 760000
variable {ι : Type*} [DecidableEq ι] {V : Finset ι} {a b : ι → ℝ} {r : ℝ}

theorem Newton.Paired.even_sum (h : Newton.Paired a V) (F : ℝ → ℤ) :
    Even (∑ i ∈ V, F (a i)) := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · exact ⟨0,by simp⟩
    obtain ⟨j,hj,he⟩ := h.other hi
    have hs := (erase_ssubset hj).trans (erase_ssubset hi)
    obtain ⟨k,hk⟩ := ih _ hs (h.erase hi hj he)
    let u := fun i => F (a i)
    refine ⟨k + u i,?_⟩
    rw [← sum_erase_add _ u hi,← sum_erase_add _ u hj]
    unfold u
    rw [he,hk]
    ring

omit [DecidableEq ι] in
theorem phase_quotient {x y : ℝ} (hc : Real.cos ((y-x)*(2*Real.pi/r)) = 1) :
    y/r - x/r = (⌊y/r⌋ : ℝ) - ⌊x/r⌋ := by
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp hc
  have hq : y/r - x/r = (k:ℝ) := by
    apply mul_right_cancel₀ (show (2:ℝ)*Real.pi ≠ 0 by positivity)
    rw [hk]
    ring
  have he : Int.fract (y/r) = Int.fract (x/r) := by
    rw [sub_eq_iff_eq_add.mp hq,add_comm,Int.fract_add_intCast]
  unfold Int.fract at he
  linarith only [he]

end AncientKRF.Soliton
end
