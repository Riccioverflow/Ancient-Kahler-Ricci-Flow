import FullKRF.GroupDirections

/-! # Finding close directions among arbitrarily small displacements -/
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


/-- Expand small steps to a common scale before using compactness. -/
theorem align (hε : 0 < ε) {a : ℕ → G}
    (ha : ∀ i, 0 < ‖p.D (a i)‖) (ht : Tendsto (fun i => ‖p.D (a i)‖) atTop (𝓝 0))
    (hr : 0 < r) :
    ∃ i j, ‖p.D (a i)‖ ≤ r ∧ ‖p.D (a j)‖ ≤ ε * ‖p.D (a i)‖ ∧
      ‖p.direction (a i) - p.direction (a j)‖ ≤ 6*ε := by
  obtain ⟨R,hR,he⟩ := p.error ε hε
  choose b hb using fun i => p.walk hε he (ha i) hR.le le_rfl
  obtain ⟨z,_,φ,hφ,hz⟩ := p.compact.tendsto_subseq
    (x := fun i => p.D (b i)) (fun i => mem_range_self (b i))
  have ht' := ht.comp hφ.tendsto_atTop
  have hf : ∀ᶠ i in atTop, ‖R • p.direction (a (φ i)) - z‖ ≤ 3 * (ε*R) := by
    filter_upwards [ht'.eventually (gt_mem_nhds (mul_pos hε hR)),
      hz.eventually (Metric.ball_mem_nhds z (mul_pos hε hR))] with i hi hz'
    have h₁ : ‖p.D (a (φ i))‖ < ε*R := hi
    have h₂ : ‖p.D (b (φ i)) - z‖ < ε*R := by
      rw [← dist_eq_norm]
      exact hz'
    refine (norm_sub_le_norm_sub_add_norm_sub _ (p.D (b (φ i))) _).trans ?_
    rw [norm_sub_rev _ (p.D (b (φ i)))]
    linarith only [hb (φ i),h₁,h₂]
  obtain ⟨i,hi,hi'⟩ := (hf.and (ht'.eventually (gt_mem_nhds hr))).exists
  obtain ⟨j,hj,hj'⟩ := (hf.and (ht'.eventually (gt_mem_nhds (mul_pos hε (ha (φ i)))))).exists
  refine ⟨φ i,φ j,le_of_lt hi',le_of_lt hj',?_⟩
  apply le_of_mul_le_mul_left _ hR
  rw [← Real.norm_of_nonneg hR.le,← norm_smul,smul_sub,Real.norm_of_nonneg hR.le]
  refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans ?_
  rw [norm_sub_rev z]
  linarith only [hi,hj]

end Expansion

end Conjugacy

end Paper
end AncientKRF
end
