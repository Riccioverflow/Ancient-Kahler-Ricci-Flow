import KRFRank.DiagonalSign

/-! # The two weak inertia indices overlap on the radical -/
noncomputable section
namespace AncientKRF.Soliton
open Module
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {e : Basis (Fin (finrank ℝ V)) ℝ V}

theorem inertia_overlap (hs : ∀ v w, B v w = B w v) {z : V}
    (hz : z ≠ 0) (hk : ∀ v, B v z = 0) :
    ∃ P Q : Submodule ℝ V, 0 < finrank ℝ P ∧ 0 < finrank ℝ Q ∧
      finrank ℝ V < finrank ℝ P + finrank ℝ Q ∧
      (∀ v ∈ P, 0 ≤ 1 * B v v) ∧ (∀ v ∈ Q, 0 ≤ (-1) * B v v) := by
  let := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  obtain ⟨d,hd⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) ⟨hs⟩
  obtain ⟨i,hi⟩ : ∃ i, d.repr z i ≠ 0 := by
    by_contra! h
    exact hz (d.repr.injective (by ext i; simp [h]))
  have he := hk (d i)
  rw [orthogonal_entry hd] at he
  have he' := (mul_eq_zero.mp he).resolve_left hi
  let s := Finset.univ.filter (fun j => 0 ≤ B (d j) (d j))
  let t := Finset.univ.filter (fun j => B (d j) (d j) ≤ 0)
  have hi₁ : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'.ge⟩
  have hi₂ : i ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'.le⟩
  have hi₃ : 0 < (s ∩ t).card := Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr ⟨hi₁,hi₂⟩⟩
  have hu : s ∪ t = Finset.univ := by
    ext j
    simp only [s,t,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact le_total _ _
  obtain ⟨P,hP,hp⟩ := orthogonal_sign hd s 1 (fun j hj => by
    rw [one_mul]; exact (Finset.mem_filter.mp hj).2)
  obtain ⟨Q,hQ,hq⟩ := orthogonal_sign hd t (-1) (fun j hj => by
    rw [neg_one_mul,neg_nonneg]; exact (Finset.mem_filter.mp hj).2)
  refine ⟨P,Q,hP.symm ▸ Finset.card_pos.mpr ⟨i,hi₁⟩,hQ.symm ▸ Finset.card_pos.mpr ⟨i,hi₂⟩,?_,hp,hq⟩
  have h := Finset.card_union_add_card_inter s t
  rw [hu,Finset.card_univ,Fintype.card_fin] at h
  omega

end AncientKRF.Soliton
end
