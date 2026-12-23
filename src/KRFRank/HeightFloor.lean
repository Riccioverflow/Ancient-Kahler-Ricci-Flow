import KRFRank.HeightWindow

/-! # A uniform lower bound for the accumulated negative part -/
noncomputable section
open Set Filter Function
open scoped Topology

namespace AncientKRF.Soliton.Band
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X]

variable {D : Orbit X} {x : X} {n m : ℕ} {ρ : ℝ}

namespace Window
variable (W : Window D)


theorem rate_pos : 0 < W.rate := one_pos.trans_le W.one_le

theorem floor (hx : x ∈ W.region) (hu : -W.radius ≤ D.height x) (n : ℕ) :
    (W.rate+1) * min (D.height x) 0 ≤ D.price n x := by
  induction n generalizing x with
  | zero =>
    rw [D.price_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [W.one_le]) (min_le_right _ _)
  | succ n ih =>
    by_cases hp : 0 ≤ D.height x
    · rw [min_eq_right hp,mul_zero]
      exact (mul_nonneg (Nat.cast_nonneg _) hp).trans (D.lower _ _)
    have hn := lt_of_not_ge hp
    rw [min_eq_left hn.le,add_comm n,D.add]
    have hl : D.height x ≤ D.price 1 x := by simpa using D.lower 1 x
    by_cases h : D.level 1 x ≤ 0
    · have hb := ih (W.forward x hx hu (h.trans W.positive.le)).1 (hu.trans (D.ge x 1))
      unfold Orbit.level at h
      rw [min_eq_left h] at hb
      have ht := W.control x hx
      rw [abs_of_neg hn] at ht
      unfold Orbit.level at ht
      linarith only [ht,hl,hb,show D.height x ≤ D.height (D.atTime 1 x) from D.ge x 1]
    have hz := (mul_nonneg (Nat.cast_nonneg n) (not_le.mp h).le).trans
      (D.lower n (D.atTime 1 x))
    linarith only [hz,hl,mul_nonpos_of_nonneg_of_nonpos W.rate_pos.le hn.le]

theorem bound (hx : x ∈ W.region) (hu : -ρ ≤ D.height x)
    (hr : 0 < ρ) (hr' : ρ ≤ W.radius) (n : ℕ) :
    -(W.rate+1) * ρ ≤ D.price n x := by
  refine le_trans ?_ (W.floor hx ((neg_le_neg hr').trans hu) n)
  rw [neg_mul,← mul_neg]
  exact mul_le_mul_of_nonneg_left (le_min hu (neg_nonpos.mpr hr.le))
    (by linarith only [W.one_le])

theorem terminal (hx : x ∈ W.region) (hu : -ρ ≤ D.height x)
    (hr : 0 < ρ) (hr' : ρ ≤ W.radius) (n : ℕ) :
    -(W.rate+1) * ρ + D.level n x ≤ D.price (n+1) x :=
  (add_le_add_left (W.bound hx hu hr hr' n) _).trans (D.step n x)

theorem propagate (hx : x ∈ W.region) (hu : -W.radius ≤ D.height x)
    (hn : D.level n x ≤ W.radius) : D.atTime n x ∈ W.region := by
  induction n with
  | zero => rwa [D.start]
  | succ n ih =>
    rw [D.shift]
    exact (W.forward _ (ih ((D.level_mono x n.le_succ).trans hn)) (hu.trans (D.ge _ _))
      (by rwa [← D.level_shift])).1


end Window
end AncientKRF.Soliton.Band
end
