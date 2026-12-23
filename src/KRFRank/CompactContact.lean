import KRFRank.VerticalPerturb
import Mathlib.Topology.Compactness.Compact

/-! # A compactness lemma for successively stronger tests of a maximum -/
noncomputable section
namespace AncientKRF.TwoPlanes
open Set
set_option maxHeartbeats 800000

private theorem nonpos_of_all_multiples {a b : ℝ} (h : ∀ K : ℝ, K*a ≤ b) : a ≤ 0 := by
  by_contra! hp
  have hm := h ((b+1)/a)
  rw [div_mul_cancel₀ _ hp.ne'] at hm
  linarith only [hm]

theorem compact_contact {P ι : Type*} [TopologicalSpace P] {S : Set P}
    (hs : IsCompact S) {H A : P → ℝ} (hH : Continuous H) (hA : Continuous A)
    (D L : ι → P → ℝ) (hD : ∀ i, Continuous (D i)) (hL : ∀ i, Continuous (L i))
    {m b : ℝ} (hm : ∀ y ∈ S, H y ≤ m)
    (ht : ∀ K : ℝ, 0 < K → ∃ y ∈ S, b ≤ A y ∧ K*(m-H y) ≤ 1 ∧
      ∀ i, K*(D i y)^2 ≤ L i y) :
    ∃ y ∈ S, b ≤ A y ∧ H y = m ∧ ∀ i, D i y = 0 := by
  let T (r : ℝ) := {y | b ≤ A y} ∩ {y | r*(m-H y) ≤ 1} ∩ ⋂ i, {y | r*(D i y)^2 ≤ L i y}
  have hc (r : ℝ) : IsClosed (T r) := by
    apply IsClosed.inter
    · exact (isClosed_le continuous_const hA).inter
        (isClosed_le (continuous_const.mul (continuous_const.sub hH)) continuous_const)
    exact isClosed_iInter fun i => isClosed_le (continuous_const.mul ((hD i).pow 2)) (hL i)
  have hn (s : Finset ℝ) : (S ∩ ⋂ i ∈ s, T i).Nonempty := by
    obtain ⟨k,hk⟩ := s.finite_toSet.bddAbove
    obtain ⟨y,hy,hb,h₁,h₂⟩ := ht (max k 1) (lt_max_of_lt_right zero_lt_one)
    refine ⟨y,hy,mem_iInter₂.mpr fun i hi => ?_⟩
    have hi' : i ≤ max k 1 := (hk hi).trans (le_max_left _ _)
    exact ⟨⟨hb,(mul_le_mul_of_nonneg_right hi' (sub_nonneg.mpr (hm y hy))).trans h₁⟩,
      mem_iInter.mpr fun j => (mul_le_mul_of_nonneg_right hi' (sq_nonneg _)).trans (h₂ j)⟩
  obtain ⟨y,hy,hh⟩ := hs.inter_iInter_nonempty T hc hn
  have he := mem_iInter.mp hh
  refine ⟨y,hy,(he 0).1.1,(hm y hy).antisymm ?_,fun i => ?_⟩
  · exact sub_nonpos.mp (nonpos_of_all_multiples (b := 1) fun r => (he r).1.2)
  exact sq_eq_zero_iff.mp ((nonpos_of_all_multiples (b := L i y)
    fun r => mem_iInter.mp (he r).2 i).antisymm (sq_nonneg _))

end AncientKRF.TwoPlanes
end
