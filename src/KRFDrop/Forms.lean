import KRFSlope.Reject

/-! # Strict positivity in the limit of two bilinear forms. -/
noncomputable section
open Set Filter
open scoped Topology

namespace AncientKRF
namespace LinearLimit
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Test any failure of a uniform bound on the fixed unit sphere.
The varying forms need only converge pointwise. -/
theorem dominates {g r : ℕ → Form V} {G R : Form V}
    (hg : ∀ v w, Tendsto (fun i => g i v w) atTop (𝓝 (G v w)))
    (hr : ∀ v w, Tendsto (fun i => r i v w) atTop (𝓝 (R v w)))
    (pos : ∀ v, v ≠ 0 → 0 < R v v) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, ∀ v, a * g i v v ≤ r i v v := by
  by_contra! hn
  have bad (j : ℕ) : ∃ i ≥ j, ∃ v : V, ‖v‖ = 1 ∧ r i v v < tolerance j * g i v v := by
    obtain ⟨i,hij,v,hv⟩ := frequently_atTop.mp (hn _ (tolerance_pos j)) j
    have hv' : v ≠ 0 := by rintro rfl; simp at hv
    have hq := inv_pos.mpr (norm_pos_iff.mpr hv')
    refine ⟨i,hij,‖v‖⁻¹ • v, norm_smul_inv_norm hv', ?_⟩
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [mul_left_comm (tolerance j),mul_left_comm (tolerance j)]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hv hq) hq
  choose k hk x hu hb using bad
  have ht : Tendsto k L atTop :=
    (tendsto_atTop_mono hk tendsto_id).mono_left cofinal
  obtain ⟨v,hv⟩ := compact_limit (a := x) (fun i => (hu i).le)
  have h1 : ‖v‖ = 1 := tendsto_nhds_unique hv.norm
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hu i).symm))
  have hR := moving_form (g := fun i => r (k i)) (G := R) (fun a b => (hr a b).comp ht) hv hv
  have hG := moving_form (g := fun i => g (k i)) (G := G) (fun a b => (hg a b).comp ht) hv hv
  have z := le_of_tendsto_of_tendsto hR ((tolerance_zero.mono_left cofinal).mul hG)
    (Eventually.of_forall fun i => (hb i).le)
  rw [zero_mul] at z
  exact (pos v (by rintro rfl; simp at h1)).not_ge z

end LinearLimit
end AncientKRF
