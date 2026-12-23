import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-! # Semidefinite subspaces in an orthogonal basis -/
noncomputable section
namespace AncientKRF.Soliton
open Module
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {e : Basis (Fin (finrank ℝ V)) ℝ V}

theorem orthogonal_entry (he : B.IsOrthoᵢ e) (v : V) (i : Fin (finrank ℝ V)) :
    B (e i) v = e.repr v i * B (e i) (e i) := by
  have hh := congrArg (B (e i)) (e.sum_repr v)
  simp only [map_sum,map_smul,smul_eq_mul] at hh
  rw [← hh,Finset.sum_eq_single i]
  · intro j _ hj
    rw [show B (e i) (e j) = 0 from he (Ne.symm hj),mul_zero]
  simp

theorem orthogonal_sign (he : B.IsOrthoᵢ e) (s : Finset (Fin (finrank ℝ V))) (σ : ℝ)
    (hs : ∀ i ∈ s, 0 ≤ σ * B (e i) (e i)) :
    ∃ U : Submodule ℝ V, finrank ℝ U = s.card ∧ ∀ v ∈ U, 0 ≤ σ * B v v := by
  let d : ↥s → V := fun i => e i
  have hd : LinearIndependent ℝ d := e.linearIndependent.comp Subtype.val Subtype.val_injective
  refine ⟨Submodule.span ℝ (Set.range d),?_,?_⟩
  · rw [finrank_span_eq_card hd,Fintype.card_coe]
  intro v hv
  have hh := congrArg (fun w => B w v) (e.sum_repr v)
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at hh
  rw [← hh,Finset.mul_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [orthogonal_entry he]
  by_cases hi : i ∈ s
  · convert mul_nonneg (sq_nonneg (e.repr v i)) (hs i hi) using 1
    ring
  have hz : e.repr v i = 0 := by
    refine Submodule.span_induction (p := fun w _ => e.repr w i = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j,rfl⟩
      have hn : (j : Fin (finrank ℝ V)) ≠ i := fun h => hi (h ▸ j.property)
      simp [d,hn]
    · simp
    · intro a b _ _ ha hb
      simp [ha,hb]
    intro c a _ ha
    simp [ha]
  simp [hz]

end AncientKRF.Soliton
end
