import KRFRank.FixedNoPass

/-! # Congruence of angular speeds and counting an exceptional weight -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF.Soliton
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]


variable {a b c r s t : ℝ}

theorem cos_turn_diff (hr : Real.cos (r*t) = 1) :
    Real.cos ((s-r)*t) = Real.cos (s*t) := by
  have h := Real.sin_sq_add_cos_sq (r*t)
  rw [hr] at h
  rw [sub_mul,Real.cos_sub,hr,show Real.sin (r*t) = 0 by nlinarith,mul_one,mul_zero,add_zero]

theorem turn_of_positive (hr : 0 < r) (hs : 0 < s) (hh : Real.cos (s*(2*Real.pi/r)) = 1) :
    ∃ k : ℕ, s = k*r ∧ 2*Real.pi/r = k*(2*Real.pi/s) := by
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp hh
  have h : s = k*r := by
    apply mul_right_cancel₀ (show (2:ℝ)*Real.pi/r ≠ 0 by positivity)
    rw [← hk,mul_assoc (k:ℝ) r,mul_div_cancel₀ _ hr.ne']
  have hk' : (0:ℝ) < k := pos_of_mul_pos_left (h ▸ hs) hr.le
  lift k to ℕ using (by exact_mod_cast hk'.le)
  push_cast at h
  refine ⟨k,h,?_⟩
  apply mul_left_cancel₀ hs.ne'
  rw [mul_left_comm s, mul_div_cancel₀ _ hs.ne']
  rw [h,mul_assoc,mul_div_cancel₀ _ hr.ne']

theorem congruent_turn {x y z t : ℝ} (h : Real.cos ((y-x)*t) = 1) :
    Real.cos ((y-z)*t) = Real.cos ((x-z)*t) := by
  have he := cos_turn_diff (s := y-z) h
  rwa [show y-z-(y-x) = x-z by ring,eq_comm] at he

open Finset

theorem matched_single_class {d e : ι → ℝ} {t a b : ℝ} (ρ : Equiv.Perm ι)
    (hr : ∀ i, Real.cos ((e (ρ i)-d i)*t) = 1)
    (hd : ∀ i, d i ≠ a → Real.cos (d i*t) = 1)
    (he : Real.cos (b*t) ≠ 1)
    (hc : (Finset.univ.filter (fun i => d i = a)).card ≤ (Finset.univ.filter (fun i => e i = b)).card) :
    ∀ i, e i ≠ b → Real.cos (e i*t) = 1 := by
  let S := Finset.univ.filter (fun i => e i = b)
  let T := Finset.univ.filter (fun i => Real.cos (e i*t) ≠ 1)
  have hu (i) : Real.cos (e (ρ i)*t) = Real.cos (d i*t) := by
    simpa only [sub_zero] using congruent_turn (z := 0) (hr i)
  have hsub : S ⊆ T := fun i hi =>
    mem_filter.mpr ⟨mem_univ i,by rw [(mem_filter.mp hi).2]; exact he⟩
  have heq : S = T := by
    apply Finset.eq_of_subset_of_card_le hsub
    refine le_trans ?_ hc
    apply Finset.card_le_card_of_injOn ρ.symm _ (ρ.symm.injective.injOn)
    intro i hi
    obtain ⟨j,rfl⟩ := ρ.surjective i
    rw [Equiv.symm_apply_apply]
    refine mem_filter.mpr ⟨mem_univ j,?_⟩
    by_contra hn
    exact (mem_filter.mp hi).2 ((hu j).trans (hd j hn))
  intro i hi
  by_contra hn
  have hmem : i ∈ T := mem_filter.mpr ⟨mem_univ i,hn⟩
  exact hi (mem_filter.mp (show i ∈ S by rwa [heq])).2


end AncientKRF.Soliton
end
