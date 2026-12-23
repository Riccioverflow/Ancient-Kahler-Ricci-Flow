import FullKRF.FormPower

/-! # Exact expansion of a rank-one perturbation of an alternating form -/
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


variable (u : ι → W) (w : W) (c : ι → ℝ)
section
omit [Fintype ι]

def shifted (s : Finset ι) (i : ι) : W := if i ∈ s then u i + c i • w else u i

theorem shifted_insert (s : Finset ι) (i : ι) :
    shifted u w c (insert i s) = update (shifted u w c s) i (u i + c i • w) := by
  funext j
  by_cases h : j = i
  · subst j; simp [shifted]
  simp [shifted,h]

theorem shifted_restore (s : Finset ι) (i : ι) (hi : i ∉ s) :
    update (shifted u w c s) i (u i) = shifted u w c s := by
  rw [update_eq_self_iff]
  simp [shifted,hi]

theorem shifted_one (s : Finset ι) (i : ι) (hi : i ∉ s) :
    α (update (shifted u w c s) i w) = α (update u i w) := by
  induction s using Finset.induction_on with
  | empty => simp [show shifted u w c ∅ = u from funext fun _ => by simp [shifted]]
  | @insert j s hj ih =>
    have hij : i ≠ j := fun h => hi (Finset.mem_insert.mpr (Or.inl h))
    have hi : i ∉ s := fun h => hi (Finset.mem_insert.mpr (Or.inr h))
    rw [shifted_insert,update_comm hij.symm,α.map_update_add,α.map_update_smul,
      α.map_update_update _ hij,smul_zero,add_zero,update_comm hij,
      shifted_restore u w c s j hj,ih hi]

theorem shifted_eval (s : Finset ι) :
    α (shifted u w c s) = α u + ∑ i ∈ s, c i * α (update u i w) := by
  induction s using Finset.induction_on with
  | empty => simp [show shifted u w c ∅ = u from funext fun _ => by simp [shifted]]
  | @insert i s hi ih =>
    rw [shifted_insert,α.map_update_add,α.map_update_smul,shifted_restore _ _ _ _ _ hi,
      shifted_one _ _ _ _ _ _ hi,ih,Finset.sum_insert hi,smul_eq_mul]
    ring


end

theorem rank_one :
    α (fun i => u i + c i • w) - α u = ∑ i, c i * α (update u i w) := by
  have he : shifted u w c Finset.univ = (fun i => u i + c i • w) :=
    funext fun i => by simp [shifted]
  rw [← he,shifted_eval,add_sub_cancel_left]

end FormPower

end Paper
end AncientKRF
end
