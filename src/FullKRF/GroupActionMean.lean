import FullKRF.GroupMean

/-! # Barycenters for left and right translations by two finite actions -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Conjugacy
set_option maxHeartbeats 850000

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Expansion
variable (p : Expansion G V) {r ε : ℝ}


variable {Γ : Type*} [Group Γ] [Fintype Γ]

def meanD (f : Γ → G) : V :=
  (Fintype.card Γ : ℝ)⁻¹ • ∑ g, p.D (f g)

theorem mean_affine (f u : Γ → G) (z : V) (A : V →ₗᵢ[ℝ] V)
    (h : ∀ i, p.D (u i) = z + A (p.D (f i))) :
    p.meanD u = z + A (p.meanD f) := by
  have hn : (Fintype.card Γ : ℝ) ≠ 0 := by positivity
  unfold meanD
  rw [Finset.sum_congr rfl (fun i _ => h i),Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_add,inv_smul_smul₀ hn,map_smul,
    map_sum]

theorem approximate_around (Γ : Type*) [Group Γ] [Fintype Γ] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℝ, M ≤ δ → ∀ (a : G) (f : Γ → G),
      (∀ i, ‖p.D (f i) - p.D a‖ ≤ M) → ∃ b, ‖p.D b - p.meanD f‖ ≤ M / 4 := by
  obtain ⟨δ,hδ,h⟩ := p.approximate_mean Γ
  refine ⟨δ,hδ,fun M hM a f hf => ?_⟩
  let u := fun i => a⁻¹ * f i
  obtain ⟨A,hA⟩ := p.left a
  have he (i) : p.D (f i) = p.D a + A (p.D (u i)) := by
    rw [← hA]
    simp [u]
  obtain ⟨c,hc⟩ := h M hM u (fun i => by
    have hi := hf i
    rw [he,add_sub_cancel_left,A.norm_map] at hi
    exact hi)
  refine ⟨a*c,?_⟩
  rw [p.mean_affine u f _ A he,hA,add_sub_add_left_eq_sub,← map_sub,A.norm_map]
  exact hc

variable (ρ σ : Γ →* G)
def move (a : G) (i : Γ) := ρ i * a * (σ i)⁻¹

theorem mean_fixed (a : G) (i : Γ) (A : V →ₗᵢ[ℝ] V)
    (hA : ∀ x, p.D (move ρ σ x i) = p.D (ρ i * (σ i)⁻¹) + A (p.D x)) :
    p.meanD (move ρ σ a) =
      p.D (ρ i * (σ i)⁻¹) + A (p.meanD (move ρ σ a)) := by
  let f := move ρ σ a
  have he (j) : move ρ σ (f j) i = f (i*j) := by
    unfold f move
    rw [map_mul,map_mul,mul_inv_rev]
    simp only [mul_assoc]
  have hm (j) : p.D (f (i*j)) = p.D (ρ i * (σ i)⁻¹) + A (p.D (f j)) :=
    (congrArg p.D (he j)).symm.trans (hA _)
  refine Eq.trans ?_ (p.mean_affine f (fun j => f (i*j)) _ A hm)
  unfold meanD
  exact congrArg ((Fintype.card Γ : ℝ)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.mulLeft i) (fun j => p.D (f j))).symm

end Expansion

end Conjugacy

end Paper
end AncientKRF
end
