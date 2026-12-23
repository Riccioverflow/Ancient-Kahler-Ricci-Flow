import KRFRank.ExhaustSum
import KRFRank.SquareRest

/-! # An interior residue that dominates the endpoint after truncation -/
noncomputable section
open Finset
namespace AncientKRF.Soliton
set_option maxHeartbeats 600000

variable {X : Type*} {S : Finset X} {p q : X} {F W : X → ℝ} {t r c : ℝ}

theorem square_peak {σ z : ℝ} (ht : 0 < t) (hr : 4*t < r)
    (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q)
    (hc : σ*(c-z) ≤ 0) (hσ : σ^2 = 1)
    (h₀ : σ*(F p-c) ≤ 0)
    (h₁ : σ*((c-F q)^2 / W q) = -(64/r))
    (h₂ : ∀ y ∈ S, y ≠ p → y ≠ q → F y = z ∨
      (σ*(F y-z) = 4*t ∧ W y = σ*t^3))
    (h₃ : ∃ y ∈ S, y ≠ p ∧ y ≠ q ∧ σ*(F y-z) = 4*t ∧ W y = σ*t^3) :
    0 < ∑ y ∈ S, σ*(max (σ*(F y-z)) 0)^2 / W y := by
  classical
  have hr' : 0 < r := by linarith only [ht,hr]
  let D := fun y => σ*(max (σ*(F y-z)) 0)^2 / W y
  have h₄ : D p = 0 := by
    unfold D
    rw [max_eq_right (show σ*(F p-z) ≤ 0 by linarith only [hc,h₀])]
    simp
  have h₅ : -(64/r) ≤ D q := by
    let u := σ*(F q-z)
    have hs : (max u 0)^2 ≤ (c-F q)^2 := by
      rcases le_total u 0 with h|h
      · rw [max_eq_right h]
        simpa using sq_nonneg (c-F q)
      rw [max_eq_left h]
      calc
        _ ≤ (σ*(F q-c))^2 := by
          apply pow_le_pow_left₀ h
          unfold u
          linarith only [hc]
        _ = (c-F q)^2 := by rw [mul_pow,hσ,one_mul,sub_sq_comm]
    have hn : σ / W q < 0 := by
      by_contra! he
      have hq' : 0 ≤ σ*((c-F q)^2 / W q) := by
        rw [show σ*((c-F q)^2 / W q) = (σ / W q)*(c-F q)^2 by ring]
        exact mul_nonneg he (sq_nonneg _)
      rw [h₁] at hq'
      exact (neg_lt_zero.mpr (by positivity : (0:ℝ) < 64/r)).not_ge hq'
    rw [← h₁]
    change _ ≤ σ*(max u 0)^2 / W q
    convert mul_le_mul_of_nonpos_left hs hn.le using 1 <;> ring
  have h₆ (y : X) (hy : σ*(F y-z) = 4*t) (hw : W y = σ*t^3) : D y = 16/t := by
    have hne' : σ ≠ 0 := by intro h; simp [h] at hσ
    unfold D
    rw [hy,hw,max_eq_left (show 0 ≤ 4*t by positivity)]
    field_simp
    ring
  have hu : 16/t ≤ ∑ y ∈ (S.erase p).erase q, D y := by
    obtain ⟨y,hy,hy₁,hy₂,hy₃,hy₄⟩ := h₃
    rw [← h₆ y hy₃ hy₄]
    refine single_le_sum (f := D) ?_ (mem_erase.mpr ⟨hy₂,mem_erase.mpr ⟨hy₁,hy⟩⟩)
    intro x hx
    obtain ⟨hqx,hx⟩ := mem_erase.mp hx
    obtain ⟨hpx,hx⟩ := mem_erase.mp hx
    rcases h₂ x hx hpx hqx with h|⟨h,h'⟩
    · simp [D,h]
    rw [h₆ x h h']
    positivity
  change 0 < ∑ y ∈ S, D y
  rw [sum_two hp hq hne,h₄]
  have hh : 64/r < 16/t := (div_lt_div_iff₀ hr' ht).mpr (by linarith only [hr])
  linarith only [h₅,hu,hh]

end AncientKRF.Soliton
end
