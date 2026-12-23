import FullKRF.FluxCancellation

/-! # Algebraic first variation formula for the normalized alternating power -/
noncomputable section
open Equiv
namespace AncientKRF
namespace Paper
namespace FormPower
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {l : ℕ}


open Function
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (u v : Slot l → V)

def firstTerm (A B : Slot l → Slot l → ℝ) (σ : Perm (Slot l)) : ℝ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, A (σ (j,false)) (σ (j,true))) *
    B (σ (i,false)) (σ (i,true))

theorem variation_term (σ : Perm (Slot l)) :
    ∑ i, pairs Ω (update u i (v i) ∘ σ) =
      firstTerm (fun i j => Ω (u i) (u j))
        (fun i j => Ω (v i) (u j) + Ω (u i) (v j)) σ := by
  rw [← Equiv.sum_comp σ (fun i => pairs Ω (update u i (v i) ∘ σ))]
  simp only [Function.update_comp_equiv,Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,pairs_update,pairs_update]
  simp only [Function.update_self,Function.update_of_ne (by simp : (i,false) ≠ (i,true)),
    Function.update_of_ne (by simp : (i,true) ≠ (i,false)),Function.comp_apply]
  ring

theorem power_variation :
    variation (power Ω l) u v = ((2:ℝ)^l * (Nat.factorial l : ℝ))⁻¹ *
      ∑ σ : Perm (Slot l), ((Perm.sign σ : ℤ) : ℝ) *
        firstTerm (fun i j => Ω (u i) (u j))
          (fun i j => Ω (v i) (u j) + Ω (u i) (v j)) σ := by
  simp only [variation,power_eval]
  rw [← Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum,variation_term]

end FormPower

end Paper
end AncientKRF
end
