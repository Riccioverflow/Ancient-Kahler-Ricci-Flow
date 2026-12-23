import KRFRank.TurnGap

/-! # The trace difference for two lists of matched endpoint speeds -/
noncomputable section
namespace AncientKRF.Soliton
open Finset
set_option maxHeartbeats 600000

theorem phase_drop {r a b : ℝ} (hr : 0 < r)
    (ha : 0 ≤ a ∧ a ≤ r) (hb : -r ≤ b ∧ b ≤ 0)
    (hc : Real.cos ((b-a)*(2*Real.pi/r)) = 1) :
    a-b = r + (if a = r then r else 0) - (if b = 0 then r else 0) := by
  by_cases hm : b-a = -2*r
  · rw [ite_eq_left (show a = r by linarith),ite_eq_right (show b ≠ 0 by linarith)]
    linarith
  have hd : |b-a| < 2*r := abs_lt.mpr ⟨lt_of_le_of_ne (by linarith)
    (by intro h; apply hm; linarith),by linarith⟩
  rcases small_turn hr hd hc with he | he
  · rw [ite_eq_right (show a ≠ r by linarith),ite_eq_left (show b = 0 by linarith)]
    linarith
  rw [abs_of_nonpos (by linarith : b-a ≤ 0)] at he
  by_cases e : b = 0
  · rw [ite_eq_left (show a = r by linarith),ite_eq_left e]
    linarith
  rw [ite_eq_right (show a ≠ r by intro h; apply e; linarith),ite_eq_right e]
  linarith

theorem phase_trace {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ r)
    (hb : ∀ i, -r ≤ b i ∧ b i ≤ 0)
    (σ : Equiv.Perm ι) (hc : ∀ i, Real.cos ((b (σ i)-a i)*(2*Real.pi/r)) = 1) :
    ∑ i, a i - ∑ i, b i =
      ((Fintype.card ι : ℝ) + (univ.filter fun i => a i = r).card -
       (univ.filter fun i => b i = 0).card) * r := by
  have hh := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl fun i _ =>
    phase_drop hr (ha i) (hb (σ i)) (hc i)
  rw [sum_sub_distrib,Equiv.sum_comp σ b,sum_sub_distrib,sum_add_distrib,
    Equiv.sum_comp σ (fun j => if b j = 0 then r else 0)] at hh
  rw [hh,← sum_filter,← sum_filter]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  ring

end AncientKRF.Soliton
end
