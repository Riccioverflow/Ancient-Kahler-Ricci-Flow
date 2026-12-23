import FullKRF.SmithRefine
import Mathlib.Tactic.FieldSimp

/-! # Uniformly bounded return times from the binary covering estimate -/
noncomputable section
namespace AncientKRF.Paper.Smith
open Set Function
variable {X : Type*}
set_option maxHeartbeats 750000

open Topology Filter Metric
namespace Doubling
variable [MetricSpace X] {p q : X} {S : X → X} {R r : ℝ} {γ : ℝ → X}

theorem return_grid (h : Orbit γ S p R) {d : ℝ} {N : ℕ}
    (hd : 0 < d) (hc : Cover γ d N) :
    ∃ a ∈ Icc R (N*d), dist (γ a) p < d := by
  obtain ⟨f,hf⟩ := hc
  let g := fun i : Fin (N+1) => f (i.val*d)
  have ret (i j : Fin (N+1)) (hji : j < i) (he : g i = g j) :
      ∃ a ∈ Icc R (N*d), dist (γ a) p < d := by
    have hlo : (j.val : ℝ) + 1 ≤ i.val := by
      exact_mod_cast (show j.val + 1 ≤ i.val from hji)
    have hhi : (i.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hj : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    have ha := mul_le_mul_of_nonneg_right hlo hd.le
    have hb := mul_le_mul_of_nonneg_right (show (i.val : ℝ) - j.val ≤ N by linarith) hd.le
    let a : ℝ := i.val*d - j.val*d
    have hl : d ≤ a := by dsimp only [a]; linarith only [ha]
    have hdist : dist (γ a) p < d := (h.diff _ _).symm.trans_lt (hf _ _ he)
    refine ⟨a,⟨?_,by dsimp only [a]; linarith only [hb]⟩,hdist⟩
    by_contra! hh
    have heq := abs_of_pos (hd.trans_le hl)
    rw [h.local_eq _ (heq.trans_le hh.le),heq] at hdist
    exact hl.not_gt hdist
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  rcases lt_or_gt_of_ne hne with hij|hji
  · exact ret j i hij he.symm
  exact ret i j hji he

theorem bounded_return [CompactSpace X] (m : Mirror S p R r) :
    ∃ B : ℝ, ∀ γ, Orbit γ S p R → ∃ a ∈ Icc R B, γ a = p := by
  obtain ⟨N,hc⟩ := initial_cover (X := X) m.pos
  refine ⟨N*r,fun γ h => ?_⟩
  have hk (k : ℕ) : ∃ a ∈ Icc R (N*r), dist (γ a) p < r/2^k := by
    have hd := div_pos m.pos (pow_pos (show (0:ℝ) < 2 by norm_num) k)
    have hh := return_grid h hd (covers h m (hc γ) k)
    rw [show (↑(N*2^k : ℕ) : ℝ) * (r/2^k) = (N:ℝ)*r by
      push_cast
      field_simp] at hh
    exact hh
  obtain ⟨b,hb,_⟩ := hk 0
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMinOn ⟨b,hb⟩
    (h.cont.dist continuous_const).continuousOn (f := fun t => dist (γ t) p)
  refine ⟨a,ha,dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)⟩
  have hlim : Tendsto (fun k : ℕ => r/2^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  apply ge_of_tendsto hlim
  filter_upwards with k
  obtain ⟨t,ht,hd⟩ := hk k
  exact (hm ht).trans hd.le

end Doubling

end AncientKRF.Paper.Smith
end
