import FullKRF.BlockPerm
import Mathlib.LinearAlgebra.Determinant

/-! # Exterior powers of two-forms divided by the factorial -/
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

def pairs (v : Slot l → V) : ℝ := ∏ i, Ω (v (i,false)) (v (i,true))

theorem pairs_update (v : Slot l → V) (i : Fin l) (a : Bool) (x : V) :
    pairs Ω (Function.update v (i,a) x) =
      Ω ((Function.update v (i,a) x) (i,false)) ((Function.update v (i,a) x) (i,true)) *
        ∏ j ∈ Finset.univ.erase i, Ω (v (j,false)) (v (j,true)) := by
  unfold pairs
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hn := (Finset.mem_erase.mp hj).1
  simp [Function.update_of_ne,hn]

def pairTensor (l : ℕ) : (Slot l → V) →ₘₗ[ℝ] ℝ :=
  MultilinearMap.mk' (pairs Ω) (by
    rintro v ⟨i,a⟩ x y
    rw [pairs_update,pairs_update,pairs_update]
    cases a <;> simp [add_mul]) (by
    rintro v ⟨i,a⟩ c x
    rw [pairs_update,pairs_update]
    cases a <;> simp [mul_assoc])

/-- The alternating top form Ω^l / l! for a skew form Ω. Each of the
l copies of Ω contributes a factor 1/2 in the alternation. -/
def power (l : ℕ) : V [⋀^Slot l]→ₗ[ℝ] ℝ :=
  ((2:ℝ)^l * (Nat.factorial l : ℝ))⁻¹ • (pairTensor Ω l).alternatization

theorem power_eval (v : Slot l → V) :
    power Ω l v = ((2:ℝ)^l * (Nat.factorial l : ℝ))⁻¹ *
      ∑ σ : Perm (Slot l), ((Perm.sign σ : ℤ) : ℝ) * pairs Ω (v ∘ σ) := by
  rw [power,smul_apply,smul_eq_mul,MultilinearMap.alternatization_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [Units.smul_def,zsmul_eq_mul]
  rfl

theorem power_scale (c : ℝ) (v : Slot l → V) :
    power (c • Ω) l v = c^l * power Ω l v := by
  rw [power_eval,power_eval,mul_left_comm (c^l)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [mul_left_comm (c^l)]
  simp [pairs,Finset.prod_mul_distrib]

theorem power_pull (f : W →ₗ[ℝ] V) (v : Slot l → W) :
    power (Ω.compl₁₂ f f) l v = power Ω l (f ∘ v) := by
  rw [power_eval,power_eval]
  rfl

end FormPower

end Paper
end AncientKRF
end
