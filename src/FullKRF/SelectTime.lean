import FullKRF.SelectBall
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.FieldSimp

/-! # Interior scalar normalization with an arbitrarily long forward buffer -/
noncomputable section
namespace AncientKRF.Paper
open Set Metric
set_option maxHeartbeats 700000

variable {X : Type*} [MetricSpace X] [ProperSpace X]
    {R : ℝ × X → ℝ} {b A L : ℝ}

theorem select_time (hb : b < 0) (ha : 0 < A) (hl : 0 ≤ L)
    (hc : ContinuousOn R (Iic 0 ×ˢ univ))
    (hu : ∀ C : ℝ, ∃ t ≤ b, ∃ x, C < R (t,x)) :
    ∃ (r : ℝ) (x : X) (Q : ℝ), 1 < Q ∧ r < 0 ∧ R (r + (-A)/Q,x) = Q ∧
      ∀ s ∈ Icc (-L) 0, ∀ y, Real.sqrt Q * dist x y ≤ L → R (r + s/Q,y) ≤ 4 * Q := by
  let ρ := -b/2
  let K := A + L
  have hρ : 0 < ρ := by unfold ρ; linarith
  have hK : 0 < K := by unfold K; linarith
  obtain ⟨t,ht,x,hx⟩ := hu ((ρ+2*K)^2 / ρ^2)
  have hneg (w : ℝ × X) (hw : dist w (t,x) ≤ ρ) : w.1 < 0 := by
    rw [Prod.dist_eq] at hw
    have hh : dist w.1 t ≤ ρ := (max_le_iff.mp hw).1
    rw [Real.dist_eq] at hh
    have hd := (abs_le.mp hh).2
    unfold ρ at hd
    linarith
  have hc' : ContinuousOn R (closedBall (t,x) ρ) :=
    hc.mono (fun w hw => ⟨(hneg w (mem_closedBall.mp hw)).le,mem_univ _⟩)
  obtain ⟨⟨u,z⟩,_,hq,hlocal⟩ := select_ball hρ hK hc'
    ((div_lt_iff₀' (sq_pos_of_pos hρ)).mp hx)
  let Q := R (u,z)
  let r := u + A/Q
  have hp : 0 < Q := zero_lt_one.trans hq
  have hs : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hp
  have hs' : 1 ≤ Real.sqrt Q := by
    simpa using Real.sqrt_le_sqrt (show 1 ≤ Q from hq.le)
  have hloc (s : ℝ) (h : s ∈ Icc (-L) 0) (y : X) (hy : Real.sqrt Q * dist z y ≤ L) :
      r + s/Q < 0 ∧ R (r+s/Q,y) ≤ 4 * Q := by
    have he : r+s/Q-u = (A+s)/Q := by unfold r; ring
    have htime : Real.sqrt Q * dist (r+s/Q) u ≤ K := by
      rw [Real.dist_eq,he,abs_div,abs_of_pos hp,← mul_div_assoc,div_le_iff₀ hp]
      conv_rhs => rw [← Real.sq_sqrt hp.le, sq]
      have hh : |A+s| ≤ K := by
        unfold K
        exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
      simpa only [mul_assoc,mul_comm,mul_left_comm] using
        (mul_le_mul_of_nonneg_left (hh.trans (le_mul_of_one_le_right hK.le hs')) hs.le)
    have hd : Real.sqrt Q * dist (r+s/Q,y) (u,z) ≤ K := by
      rw [Prod.dist_eq,mul_max_of_nonneg _ _ hs.le]
      exact max_le htime (by rw [dist_comm]; exact hy.trans (le_add_of_nonneg_left ha.le))
    have H := hlocal (r+s/Q,y) hd
    exact ⟨hneg _ H.1.le,H.2⟩
  refine ⟨r,z,Q,hq,?_,?_,fun s h y hy => (hloc s h y hy).2⟩
  · simpa using (hloc 0 ⟨neg_nonpos.mpr hl,le_rfl⟩ z (by simpa using hl)).1
  · rw [show r + (-A)/Q = u by unfold r; ring]

end AncientKRF.Paper
end
