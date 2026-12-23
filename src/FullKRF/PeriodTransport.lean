import FullKRF.FactorPeriods

/-! # Persistence, injectivity and endpoint mass of the selected factors -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {m l : ℕ} {a α e x y u v A V R S t : ℝ}

namespace FactorPeriods
variable {P Q T : FactorPeriods m}

theorem Same.scale {i j} (h : P.Same Q i j) (h₀ : Margins m α a e)
    (hr : 0 < R) (hs : 0 < S) (hP : P.Estimates R a e) (hQ : Q.Estimates S a e)
    (hi : a/2 ≤ P.s i) (hj : a/2 ≤ Q.s j) :
    (1-2*e)*(R*P.s i) ≤ S*Q.s j := by
  have h' := hQ j hj
  rw [← h.1,← h.2.1,← h.2.2] at h'
  exact (hP i hi).compare h' (mul_pos hr (P.pos i)) (mul_pos hs (Q.pos j))
    (P.vol_pos i) (P.dim_pos i) h₀.nonneg h₀.small

theorem Tracked.step (h : P.Tracked Q a) (h' : Q.Match T a)
    (h₀ : Margins m α a e) (hs : 0 < S) (hsr : S ≤ R)
    (hP : P.Estimates R a e) (hT : T.Estimates S a e) : P.Tracked T a := by
  obtain ⟨j,hj,hij⟩ := h
  obtain ⟨k,hk,hjk⟩ := h'
  have ha := h₀.floor_pos
  let g : P.Above (4*a) → Q.Above a := fun i => ⟨j i,by linarith only [ha,(hij i).2]⟩
  have hg : Function.Injective g := fun _ _ h => hj (congrArg Subtype.val h)
  refine ⟨k ∘ g,hk.comp hg,fun i => ?_⟩
  obtain ⟨hh,hu⟩ := hjk (g i)
  have ht : P.Same T i.val (k (g i)) := (hij i).1.trans hh
  have hr : 0 < R := hs.trans_le hsr
  have hi := i.property
  have hb := ht.scale h₀ hr hs hP hT (by linarith) hu
  refine ⟨ht,lt_of_mul_lt_mul_left ?_ hs.le⟩
  calc
    S * (2*a) ≤ R * (2*a) := mul_le_mul_of_nonneg_right hsr (by positivity)
    _ = (1/2)*(R*(4*a)) := by ring
    _ ≤ (1/2)*(R*P.s i.val) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hr.le) (by norm_num)
    _ < (1-2*e)*(R*P.s i.val) := mul_lt_mul_of_pos_right h₀.multiplier.1 (mul_pos hr (P.pos _))
    _ ≤ _ := hb

theorem Tracked.bound (h : P.Tracked Q a) (h₀ : Margins m α a e)
    (hr : 0 < R) (hs : 0 < S) (hP : P.Estimates R a e) (hQ : Q.Estimates S a e) :
    (1-α)*R < S := by
  obtain ⟨j,hj,hij⟩ := h
  have ha := h₀.floor_pos
  have hm : 0 < 1-2*e := lt_trans (by norm_num) h₀.multiplier.1
  have ht : 1-4*m*a ≤ P.total (4*a) := by
    apply le_trans _ (P.total_ge (show 0 ≤ 4*a by positivity))
    exact le_of_eq (by ring)
  calc
    (1-α)*R < (1-2*e)*(1-4*m*a)*R := mul_lt_mul_of_pos_right h₀.final hr
    _ ≤ (1-2*e)*P.total (4*a)*R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hm.le) hr.le
    _ = ∑ i : P.Above (4*a), (1-2*e)*(R*P.s i.val) := by
      rw [← Finset.mul_sum,← Finset.mul_sum,total]
      ring
    _ ≤ ∑ i : P.Above (4*a), S*Q.s (j i) := by
      apply Finset.sum_le_sum
      intro i _
      exact (hij i).1.scale h₀ hr hs hP hQ (by linarith only [ha,i.property])
        (by linarith only [ha,(hij i).2])
    _ ≤ S := by
      rw [← Finset.mul_sum]
      exact (mul_le_of_le_one_right hs.le (Q.sum_le j hj))

end FactorPeriods

end Paper
end AncientKRF
end
