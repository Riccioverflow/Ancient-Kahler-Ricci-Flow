import FullKRF.GroupActionMean

/-! # Local conjugacy of two actions of a finite group -/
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

theorem minimum (ρ σ : Γ →* G) :
    ∃ (a : G) (M : ℝ), (∀ i, ‖p.D (move ρ σ a i) - p.D a‖ ≤ M) ∧
      ∀ (b : G) (L : ℝ), (∀ i, ‖p.D (move ρ σ b i) - p.D b‖ ≤ L) → M ≤ L := by
  choose A hA using fun i => p.translate (ρ i) (σ i)⁻¹
  let f (i : Γ) (v : V) := ‖p.D (ρ i * (σ i)⁻¹) + A i v - v‖
  let F (v : V) := Finset.univ.sup' Finset.univ_nonempty (fun i => f i v)
  have hc : Continuous F :=
    Continuous.finset_sup'_apply (f := f) Finset.univ_nonempty fun i _ =>
      ((continuous_const.add (A i).continuous).sub continuous_id).norm
  obtain ⟨_,⟨a,rfl⟩,hm⟩ := p.compact.exists_isMinOn (range_nonempty _) hc.continuousOn
  refine ⟨a,F (p.D a),fun i => ?_,fun b L h => ?_⟩
  · rw [move,hA]
    exact Finset.le_sup' (fun i => f i (p.D a)) (Finset.mem_univ i)
  · refine (hm (mem_range_self b)).trans (Finset.sup'_le _ _ ?_)
    intro i _
    have h' := h i
    rw [move,hA] at h'
    exact h'

theorem local_conjugacy (Γ : Type*) [Group Γ] [Fintype Γ] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ σ : Γ →* G, (∀ i, ‖p.D (ρ i) - p.D (σ i)‖ ≤ δ) →
      ∃ a : G, ∀ i, ρ i * a = a * σ i := by
  obtain ⟨δ,hδ,hm⟩ := p.approximate_around Γ
  refine ⟨δ,hδ,?_⟩
  intro ρ σ h
  obtain ⟨a,M,ha,hM⟩ := p.minimum ρ σ
  have hs : M ≤ δ := by
    refine hM 1 δ (fun i => ?_)
    obtain ⟨B,hB⟩ := p.right (σ i)⁻¹
    have hh := (B.norm_map (p.D (ρ i) - p.D (σ i))).trans_le (h i)
    rw [map_sub] at hh
    have he := hB (σ i)
    rw [mul_inv_cancel] at he
    rw [move,mul_one,hB,he,add_sub_add_left_eq_sub]
    exact hh
  obtain ⟨b,hb⟩ := hm M hs a (move ρ σ a) ha
  have hl : M ≤ M / 2 := by
    apply hM b
    intro i
    obtain ⟨A,hA⟩ := p.translate (ρ i) (σ i)⁻¹
    let z := p.meanD (move ρ σ a)
    have he : ‖p.D (move ρ σ b i) - z‖ ≤ M / 4 := by
      have hf := p.mean_fixed ρ σ a i A hA
      change z = _ at hf
      rw [hf,move,hA,add_sub_add_left_eq_sub,← map_sub,A.norm_map]
      exact hb
    refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ?_
    rw [norm_sub_rev z]
    change ‖p.D b - z‖ ≤ _ at hb
    linarith only [he,hb]
  refine ⟨a,fun i => ?_⟩
  have he := p.faithful (sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm ((ha i).trans (by linarith : M ≤ 0)) (norm_nonneg _))))
  exact mul_inv_eq_iff_eq_mul.mp he

end Expansion

end Conjugacy

end Paper
end AncientKRF
end
