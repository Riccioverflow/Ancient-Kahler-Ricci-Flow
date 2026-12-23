import KRFRank.SquarePeak

/-! # Obstruction to a separated pair of inner levels by quadratic localization -/
noncomputable section
open Finset
namespace AncientKRF.Soliton
set_option maxHeartbeats 600000

variable {X : Type*} {S : Finset X} {p q : X} {F W : X → ℝ} {t r c : ℝ}

theorem square_obstruction (ht : 0 < t) (hr : 4*t < r)
    (hp : p ∈ S) (hq : q ∈ S) (hp' : F p < c) (hq' : c < F q)
    (hc : c ≤ 3 - 2*t ∨ 3 + 2*t ≤ c)
    (h₀ : (c-F p)^2 / W p = 64/r) (h₁ : (c-F q)^2 / W q = -(64/r))
    (h₂ : ∀ y ∈ S, y ≠ p → y ≠ q →
      (F y = 3 - 2*t ∧ W y = -t^3) ∨ (F y = 3 + 2*t ∧ W y = t^3))
    (h₃ : ∃ y ∈ S, y ≠ p ∧ y ≠ q ∧ F y ≠ c)
    (h₄ : ∑ y ∈ S, (c-F y)^2 / W y = 0)
    (h₅ : ∀ σ z : ℝ, σ*(c-z) ≤ 0 →
      ∑ y ∈ S, σ*(max (σ*(F y-z)) 0)^2 / W y ≤ 0) : False := by
  classical
  have hpq : p ≠ q := fun e => (hp'.trans hq').ne (congrArg F e)
  let D := fun y => (c-F y)^2 / W y
  let Y := (S.erase p).erase q
  have hs : ∑ y ∈ Y, D y = 0 := by
    rw [sum_two hp hq hpq,h₀,h₁,add_neg_cancel,zero_add] at h₄
    exact h₄
  have hex : ∃ y ∈ Y, D y ≠ 0 := by
    obtain ⟨y,hy,hp'',hq'',hy'⟩ := h₃
    refine ⟨y,mem_erase.mpr ⟨hq'',mem_erase.mpr ⟨hp'',hy⟩⟩,
      div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hy'.symm)) ?_⟩
    rcases h₂ y hy hp'' hq'' with ⟨_,h⟩|⟨_,h⟩
    · rw [h]
      exact neg_ne_zero.mpr (pow_ne_zero _ ht.ne')
    rw [h]
    positivity
  rcases hc with hl|hu
  · have hz : (1:ℝ)*(c-(3-2*t)) ≤ 0 := by linarith only [hl]
    apply (h₅ 1 (3-2*t) hz).not_gt
    refine square_peak ht hr hp hq hpq hz (by norm_num) (by linarith only [hp'])
      (by rw [one_mul]; exact h₁) ?_ ?_
    · intro y hy hy₁ hy₂
      rcases h₂ y hy hy₁ hy₂ with ⟨e,_⟩|⟨e,h⟩
      · exact .inl e
      exact .inr ⟨by rw [e]; ring,by rw [h,one_mul]⟩
    obtain ⟨y,hy,hy'⟩ := exists_pos_of_sum_zero_of_exists_nonzero D hs hex
    obtain ⟨hy₂,hy⟩ := mem_erase.mp hy
    obtain ⟨hy₁,hy⟩ := mem_erase.mp hy
    refine ⟨y,hy,hy₁,hy₂,?_⟩
    rcases h₂ y hy hy₁ hy₂ with ⟨_,h⟩|⟨e,h⟩
    · unfold D at hy'
      rw [h] at hy'
      exact (hy'.not_ge (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (neg_nonpos.mpr (by positivity)))).elim
    exact ⟨by rw [e]; ring,by rw [h,one_mul]⟩
  have hz : (-1:ℝ)*(c-(3+2*t)) ≤ 0 := by linarith only [hu]
  apply (h₅ (-1) (3+2*t) hz).not_gt
  refine square_peak ht hr hq hp hpq.symm hz (by norm_num) (by linarith only [hq'])
    (by rw [neg_one_mul,h₀]) ?_ ?_
  · intro y hy hy₂ hy₁
    rcases h₂ y hy hy₁ hy₂ with ⟨e,h⟩|⟨e,_⟩
    · exact .inr ⟨by rw [e]; ring,by rw [h,neg_one_mul]⟩
    exact .inl e
  obtain ⟨y,hy,hy'⟩ := exists_neg_of_sum_zero_of_exists_nonzero D hs hex
  obtain ⟨hy₂,hy⟩ := mem_erase.mp hy
  obtain ⟨hy₁,hy⟩ := mem_erase.mp hy
  refine ⟨y,hy,hy₂,hy₁,?_⟩
  rcases h₂ y hy hy₁ hy₂ with ⟨e,h⟩|⟨_,h⟩
  · exact ⟨by rw [e]; ring,by rw [h,neg_one_mul]⟩
  unfold D at hy'
  rw [h] at hy'
  exact (hy'.not_ge (by positivity)).elim

end AncientKRF.Soliton
end
