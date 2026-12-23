import FullKRF.DualExp

/-! # Concentration of exponential tests at a zero with vanishing horizontal gradient -/
noncomputable section
open Set Filter Topology
namespace AncientKRF
namespace Paper
set_option maxHeartbeats 520000
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => X →L[ℝ] ℝ

namespace DualSlice
variable {L : Set (X →L[ℝ] ℝ)} {S T : X} {p : X →L[ℝ] ℝ}

variable {Z : Type*} [TopologicalSpace Z] {K : Set Z} {E f g : Z → ℝ} {z : Z}

theorem peak {H C : ℝ} (hK : IsCompact K) (he : ContinuousOn E K)
    (hf : Continuous f) (hg : ContinuousOn g K) (hb : ∀ w ∈ K, f w ≤ H)
    (hn : ∀ w ∈ K, 0 ≤ E w) (hs : ∀ w ∈ K, 0 ≤ g w) (hz : z ∈ K) (h₀ : E z = 0)
    (h : ∀ k : ℝ, 1 ≤ k → ∀ w ∈ K,
      (∀ u ∈ K, E w - bump k H (f w) ≤ E u - bump k H (f u)) → k * g w ≤ C) :
    ∃ w ∈ K, E w = 0 ∧ f z ≤ f w ∧ g w = 0 := by
  let K' := K ∩ {w | f z ≤ f w}
  have hc : IsCompact K' := hK.inter_right (isClosed_le continuous_const hf)
  have hne : K'.Nonempty := ⟨z,hz,show f z ≤ f z from le_rfl⟩
  obtain ⟨v,⟨hv,hv'⟩,hm⟩ := hc.exists_isMinOn hne
    ((he.add hg).mono (show K' ⊆ K from inter_subset_left))
  have hv₀ : E v + g v ≤ 0 := by
    by_contra! hp
    obtain ⟨k,hk⟩ := exists_gt (max (1:ℝ) ((1+C)/(E v + g v)))
    have hk' : 1 ≤ k := (le_max_left _ _).trans hk.le
    have hk₀ := zero_lt_one.trans_le hk'
    have hlt := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hk)
    have ht : ContinuousOn (fun w => E w - bump k H (f w)) K := by
      unfold bump speed
      fun_prop
    obtain ⟨w,hw,hw'⟩ := hK.exists_isMinOn ⟨z,hz⟩ ht
    have hh : E w - bump k H (f w) ≤ E z - bump k H (f z) := hw' hz
    rw [h₀] at hh
    have hl : f z ≤ f w := bump_mono hk₀ (H := H) (by linarith only [hn _ hw,hh])
    have hw₀ : E w ≤ speed k H (f w) / k := by
      have ha : 0 ≤ bump k H (f z) := div_nonneg (speed_pos _ _ _).le hk₀.le
      change E w ≤ bump k H (f w)
      linarith only [hh,ha]
    have h₁ := ((le_div_iff₀ hk₀).mp hw₀).trans (speed_le hk₀.le (hb w hw))
    have h₂ := h k hk' w hw fun _ hu => hw' hu
    have hvw : E v + g v ≤ E w + g w := hm (show w ∈ K' from ⟨hw,hl⟩)
    linarith only [h₁,h₂,hlt,mul_le_mul_of_nonneg_left hvw hk₀.le]
  exact ⟨v,hv,le_antisymm (by linarith only [hv₀,hs _ hv]) (hn _ hv),hv',
    le_antisymm (by linarith only [hv₀,hn _ hv]) (hs _ hv)⟩

end DualSlice

end Paper
end AncientKRF
end
