import FullKRF.FormPower

/-! # A Lipschitz constant for the normalized exterior power -/
noncomputable section
open Equiv
namespace AncientKRF
namespace Paper
namespace FormPower
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {l : ℕ}


theorem prod_error {ι : Type*} (f g : ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ i, |f i| ≤ 2) (hg : ∀ i, |g i| ≤ 1) (he : ∀ i, |f i - g i| ≤ δ)
    (s : Finset ι) : |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ (s.card:ℝ) * 2^s.card * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hb : |∏ j ∈ s, g j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hg j)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    calc
      _ = |f i * (∏ j ∈ s, f j - ∏ j ∈ s, g j) + (f i - g i) * ∏ j ∈ s, g j| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 2 * ((s.card:ℝ) * 2^s.card * δ) + δ * 1 := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul (hf i) ih (abs_nonneg _) (by norm_num))
          (mul_le_mul (he i) hb (abs_nonneg _) hδ)
      _ ≤ _ := by
        have hx : (1:ℝ) ≤ 2^s.card := one_le_pow₀ (by norm_num)
        rw [Nat.cast_add,Nat.cast_one,pow_succ]
        linarith only [mul_le_mul_of_nonneg_right hx hδ,hδ]

def cost (m : ℕ) : ℝ := ((2*m).factorial : ℝ) * (m * (2:ℝ)^m)

theorem cost_mono {m : ℕ} (hl : l ≤ m) : cost l ≤ cost m := by
  unfold cost
  gcongr
  norm_num

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (Ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

theorem power_error {m : ℕ} (hl : l ≤ m) (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v : Slot l → V)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (hΩ : ∀ i j, |Ω (v i) (v j)| ≤ 1)
    (ha : ∀ i j, |A (v i) (v j) - Ω (v i) (v j)| ≤ δ) :
    |power A l v - power Ω l v| ≤ cost m * δ := by
  have hb (i j) : |A (v i) (v j)| ≤ 2 :=
    by linarith only [hd,hΩ i j,(abs_sub_abs_le_abs_sub _ _).trans (ha i j)]
  have h1 : (1:ℝ) ≤ 2^l * (l.factorial:ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by exact_mod_cast Nat.factorial_pos l)
  rw [power_eval,power_eval,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < ((2:ℝ)^l * ↑l.factorial)⁻¹)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ h1)).trans
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _σ : Perm (Slot l), (l:ℝ) * 2^l * δ := by
      apply Finset.sum_le_sum
      intro σ _
      rw [← mul_sub,abs_mul]
      have hs : |((Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs <;> simp [hs]
      rw [hs,one_mul]
      simpa only [pairs,Function.comp_apply,Finset.card_univ,Fintype.card_fin] using
        prod_error (fun i => A (v (σ (i,false))) (v (σ (i,true))))
          (fun i => Ω (v (σ (i,false))) (v (σ (i,true)))) hδ
          (fun _ => hb _ _) (fun _ => hΩ _ _) (fun _ => ha _ _) Finset.univ
    _ = cost l * δ := by
      simp [cost,Slot,Fintype.card_perm,mul_assoc,Nat.mul_comm l 2]
    _ ≤ _ := mul_le_mul_of_nonneg_right (cost_mono hl) hδ

end FormPower

end Paper
end AncientKRF
end
