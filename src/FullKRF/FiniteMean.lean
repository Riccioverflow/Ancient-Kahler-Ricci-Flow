import FullKRF.FiniteGap

/-! # Barycenters for the Euclidean component of the covering group -/
noncomputable section
open Set Function
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Atlas
set_option maxHeartbeats 600000

variable {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (ρ : Γ →* (V ≃ᵢ V)) {R r : ℝ}

section Mean
variable [Fintype Γ]

def mean (x : V) : V := (Fintype.card Γ : ℝ)⁻¹ • ∑ a : Γ, ρ a x

theorem mean_fixed (x : V) (a : Γ) : ρ a (mean ρ x) = mean ρ x := by
  let f := ρ a
  let u := fun b => ρ b x
  have hs : (∑ b : Γ, f (u b)) = ∑ b : Γ, u b := by
    have hm (b : Γ) : f (u b) = u (Equiv.mulLeft a b) := by
      change ρ a (ρ b x) = ρ (a*b) x
      rw [map_mul,IsometryEquiv.mul_apply]
    simp_rw [hm]
    exact Equiv.sum_comp (Equiv.mulLeft a) u
  let S := ∑ b : Γ, u b
  have hL : f.toRealLinearIsometryEquiv S = S - (Fintype.card Γ:ℝ) • f 0 := by
    unfold S
    rw [map_sum]
    simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply,Finset.sum_sub_distrib,hs,
      Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
  have hd : (Fintype.card Γ:ℝ) ≠ 0 := by positivity
  have h := f.toRealLinearIsometryEquiv.map_smul (Fintype.card Γ:ℝ)⁻¹ S
  rw [hL,IsometryEquiv.toRealLinearIsometryEquiv_apply,smul_sub,inv_smul_smul₀ hd] at h
  exact sub_left_inj.mp h

theorem mean_dist (x : V) (ha : ∀ a, disp ρ x a < r) : dist (mean ρ x) x ≤ r := by
  let k : ℝ := Fintype.card Γ
  have hk : 0 < k := by unfold k; positivity
  have he : mean ρ x - x = k⁻¹ • ∑ a : Γ, (ρ a x - x) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ]
    change _ = _ - k⁻¹ • k • x
    rw [inv_smul_smul₀ hk.ne']
    rfl
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hk)]
  apply (inv_mul_le_iff₀ hk).mpr
  refine (norm_sum_le _ _).trans ?_
  have h (a : Γ) : ‖ρ a x - x‖ ≤ r := by rw [← dist_eq_norm]; exact (ha a).le
  exact (Finset.sum_le_sum (fun a _ => h a)).trans_eq (by simp [k])

end Mean

/-- A finite affine isometry group has a common fixed point. -/
theorem fixed_center [Finite Γ] : ∃ p : V, ∀ a, ρ a p = p := by
  let : Fintype Γ := Fintype.ofFinite Γ
  exact ⟨mean ρ 0,mean_fixed ρ 0⟩

/-- Translating that point to zero makes the action orthogonal. -/
theorem orthogonal [Finite Γ] :
    ∃ p : V, ∃ σ : Γ →* (V ≃ₗᵢ[ℝ] V), ∀ a z, ρ a (z+p) = σ a z + p := by
  obtain ⟨p,hp⟩ := fixed_center ρ
  let L := fun a => (ρ a).toRealLinearIsometryEquiv
  have he (a : Γ) (z : V) : ρ a (z+p) = L a z + p := by
    have h := (L a).map_add z p
    simp only [L,IsometryEquiv.toRealLinearIsometryEquiv_apply,hp] at h
    unfold L
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]
    calc
      _ = (ρ a (z+p) - ρ a 0) + ρ a 0 := (sub_add_cancel _ _).symm
      _ = _ := by rw [h]; abel
  refine ⟨p,{toFun := L, map_one' := ?_, map_mul' := ?_},he⟩
  · apply LinearIsometryEquiv.ext
    intro z
    suffices L 1 z + p = z + p from add_right_cancel this
    rw [← he,map_one]
    rfl
  · intro a b
    apply LinearIsometryEquiv.ext
    intro z
    suffices L (a*b) z + p = L a (L b z) + p from add_right_cancel this
    rw [← he,← he,← he,map_mul,IsometryEquiv.mul_apply]

end Atlas

end Paper
end AncientKRF
end
