import FullKRF.FormPower

/-! # Normalization in complex orthonormal frames -/
noncomputable section
open Equiv
namespace AncientKRF
namespace Paper
namespace FormPower
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {l : ℕ}


variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (Ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

/-- Evaluation in an ordered complex orthonormal frame. -/
structure Paired (v : Slot l → V) : Prop where
  off : ∀ i j : Slot l, i.1 ≠ j.1 → Ω (v i) (v j) = 0
  pos : ∀ i, Ω (v (i,false)) (v (i,true)) = 1
  neg : ∀ i, Ω (v (i,true)) (v (i,false)) = -1

variable {Ω} {v : Slot l → V}

theorem Paired.entry (h : Paired Ω v) (i : Fin l) (σ : Perm Bool) :
    Ω (v (i,σ false)) (v (i,σ true)) = ((Perm.sign σ : ℤ) : ℝ) := by
  have hn : σ false ≠ σ true := σ.injective.ne (by decide)
  cases hf : σ false <;> cases ht : σ true <;> rw [hf,ht] at hn
  · exact (hn rfl).elim
  · have he : σ = 1 := by
      apply Equiv.ext
      rintro (_ | _)
      · exact hf
      · exact ht
    rw [he,h.pos]
    simp
  · have he : σ = Equiv.swap false true := by
      apply Equiv.ext
      rintro (_ | _) <;> simp [hf,ht]
    rw [he,h.neg,Perm.sign_swap (by decide : false ≠ true)]
    simp
  · exact (hn rfl).elim

theorem Paired.shuffle_pairs (h : Paired Ω v) (b : Blocks l) :
    pairs Ω (v ∘ shuffle b) = ((Perm.sign (shuffle b) : ℤ) : ℝ) := by
  rw [shuffle_sign,Units.coe_prod,Int.cast_prod]
  exact Finset.prod_congr rfl fun i _ => h.entry (b.1 i) (b.2 i)

theorem Paired.outside (h : Paired Ω v) (σ : Perm (Slot l))
    (hs : σ ∉ Set.range shuffle) : pairs Ω (v ∘ σ) = 0 := by
  have hn : ¬ ∀ i, (σ (i,false)).1 = (σ (i,true)).1 := fun hp => hs (shuffle_of_pairs σ hp)
  obtain ⟨i,hi⟩ := not_forall.mp hn
  exact Finset.prod_eq_zero (Finset.mem_univ i) (h.off _ _ hi)

theorem Paired.power_eq_one (h : Paired Ω v) : power Ω l v = 1 := by
  rw [power_eval]
  have hs := Fintype.sum_of_injective shuffle shuffle_injective
    (fun _ : Blocks l => (1 : ℝ))
    (fun σ => ((Perm.sign σ : ℤ) : ℝ) * pairs Ω (v ∘ σ))
    (fun σ hσ => by rw [h.outside σ hσ,mul_zero]) (fun b => by
      rw [h.shuffle_pairs,← Int.cast_mul,Int.units_coe_mul_self,Int.cast_one])
  rw [← hs,Finset.sum_const,Finset.card_univ,blocks_card,nsmul_eq_mul,mul_one]
  push_cast
  exact inv_mul_cancel₀ (by positivity)

end FormPower

end Paper
end AncientKRF
end
