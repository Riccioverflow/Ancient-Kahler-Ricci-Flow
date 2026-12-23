import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Comparing dimensions by vanishing outside two coordinate sets -/
noncomputable section
namespace AncientKRF.Soliton
open Finset Module
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {a b u v : ι → ℝ}

theorem supported_card_le (S T : Finset ι)
    (hi : ∀ c : ι → ℝ, (∀ i, c i ≠ 0 → i ∈ S) → (∀ j ∈ T, L c j = 0) → c = 0) :
    S.card ≤ T.card := by
  let A : (ι → ℝ) →ₗ[ℝ] ((↥(Sᶜ) → ℝ) × (↥T → ℝ)) :=
    { toFun := fun c => (fun i => c i,fun j => L c j)
      map_add' := fun c d => by simp only [map_add]; rfl
      map_smul' := fun r c => by simp only [map_smul,RingHom.id_apply]; rfl }
  have ha : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro c hc
    apply hi c
    · intro i hn
      by_contra hh
      exact hn (congrFun (congrArg Prod.fst hc) (⟨i,mem_compl.mpr hh⟩ : ↥(Sᶜ)))
    exact fun j hj => congrFun (congrArg Prod.snd hc) (⟨j,hj⟩ : ↥T)
  have hd := LinearMap.finrank_le_finrank_of_injective ha
  rw [finrank_prod,finrank_pi,finrank_pi,finrank_pi,
    Fintype.card_coe,Fintype.card_coe,Finset.card_compl] at hd
  have h := Finset.card_le_univ S
  omega

omit [DecidableEq ι] in
theorem lower_image
    (hn : ∀ c, ∑ j, (L c j)^2 = ∑ i, (c i)^2)
    (hl : ∀ c, c ≠ 0 → ∑ j, b j * (L c j)^2 < ∑ i, a i * (c i)^2)
    (c : ι → ℝ) (r : ℝ) (hc : c ≠ 0) (hs : ∀ i, c i ≠ 0 → a i ≤ r) :
    ∃ j, L c j ≠ 0 ∧ b j < r := by
  by_contra! h
  apply (hl c hc).not_ge
  calc
    _ ≤ ∑ i, r * (c i)^2 := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : c i = 0
      · simp [hi]
      exact mul_le_mul_of_nonneg_right (hs i hi) (sq_nonneg _)
    _ = ∑ j, r * (L c j)^2 := by rw [← mul_sum,← mul_sum,hn]
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : L c j = 0
      · simp [hj]
      exact mul_le_mul_of_nonneg_right (h j hj) (sq_nonneg _)

end AncientKRF.Soliton
end
