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

/-- No compactness in the time direction outside the given interval is used. -/
theorem select_finite {ρ : ℝ} (hρ : 0 < ρ) (ha : 0 < A) (hl : 0 ≤ L)
    (hc : ContinuousOn R (Icc 0 2 ×ˢ univ))
    (t : ℝ) (ht : ρ ≤ t) (ht' : t + ρ ≤ 2) (x : X)
    (hx : (ρ + 2*(A+L))^2 / ρ^2 < R (t,x)) :
    ∃ (r : ℝ) (z : X) (Q : ℝ), 1 < Q ∧ r ∈ Icc (0:ℝ) 2 ∧ 0 ≤ r + (-L)/Q ∧
      R (r + (-A)/Q,z) = Q ∧
      ∀ s ∈ Icc (-L) 0, ∀ y, Real.sqrt Q * dist z y ≤ L → R (r + s/Q,y) ≤ 4 * Q := by
  let K := A + L
  have hK : 0 < K := by unfold K; linarith
  have htime (w : ℝ × X) (hw : dist w (t,x) ≤ ρ) : w.1 ∈ Icc (0:ℝ) 2 := by
    rw [Prod.dist_eq] at hw
    have hh : dist w.1 t ≤ ρ := (max_le_iff.mp hw).1
    rw [Real.dist_eq] at hh
    exact ⟨by linarith [(abs_le.mp hh).1],by linarith [(abs_le.mp hh).2]⟩
  have hc' : ContinuousOn R (closedBall (t,x) ρ) :=
    hc.mono (fun w hw => ⟨htime w (mem_closedBall.mp hw),mem_univ _⟩)
  obtain ⟨⟨u,z⟩,_,hq,hlocal⟩ := select_ball hρ hK hc'
    ((div_lt_iff₀' (sq_pos_of_pos hρ)).mp hx)
  let Q := R (u,z)
  let r := u + A/Q
  have hp : 0 < Q := zero_lt_one.trans hq
  have hs : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hp
  have hs' : 1 ≤ Real.sqrt Q := by
    simpa using Real.sqrt_le_sqrt (show 1 ≤ Q from hq.le)
  have hloc (s : ℝ) (h : s ∈ Icc (-L) 0) (y : X) (hy : Real.sqrt Q * dist z y ≤ L) :
      r + s/Q ∈ Icc (0:ℝ) 2 ∧ R (r+s/Q,y) ≤ 4 * Q := by
    have he : r+s/Q-u = (A+s)/Q := by unfold r; ring
    have htimeBound : Real.sqrt Q * dist (r+s/Q) u ≤ K := by
      rw [Real.dist_eq,he,abs_div,abs_of_pos hp,← mul_div_assoc,div_le_iff₀ hp]
      conv_rhs => rw [← Real.sq_sqrt hp.le, sq]
      have hh : |A+s| ≤ K := by
        unfold K
        exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
      simpa only [mul_assoc,mul_comm,mul_left_comm] using
        (mul_le_mul_of_nonneg_left (hh.trans (le_mul_of_one_le_right hK.le hs')) hs.le)
    have hd : Real.sqrt Q * dist (r+s/Q,y) (u,z) ≤ K := by
      rw [Prod.dist_eq,mul_max_of_nonneg _ _ hs.le]
      exact max_le htimeBound (by rw [dist_comm]; exact hy.trans (le_add_of_nonneg_left ha.le))
    have H := hlocal (r+s/Q,y) hd
    exact ⟨htime _ H.1.le,H.2⟩
  refine ⟨r,z,Q,hq,?_,?_,?_,fun s h y hy => (hloc s h y hy).2⟩
  · simpa using (hloc 0 ⟨neg_nonpos.mpr hl,le_rfl⟩ z (by simpa using hl)).1
  · exact (hloc (-L) ⟨le_rfl,neg_nonpos.mpr hl⟩ z (by simpa using hl)).1.1
  · rw [show r + (-A)/Q = u by unfold r; ring]

end AncientKRF.Paper
end
