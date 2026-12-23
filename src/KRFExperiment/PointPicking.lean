import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-sided point selection for Lemma 3.2

This part of the blow-up argument needs no regularity or spatial compactness.
The selection is by a strict approximation to a supremum.
-/

namespace AncientKRF
open Set
variable {X : Type*} {R K : ℝ → X → ℝ}

/-- Failure of the norm version of the Type I estimate forces arbitrarily
large weighted scalar curvature, assuming the uniform and pointwise bounds. -/
theorem typeII_scalar {B C : ℝ} (hB : 0 ≤ B) (hC : 0 < C)
    (bd : ∀ t ≤ 0, ∀ x, K t x ≤ B)
    (pinch : ∀ t ≤ 0, ∀ x, K t x ≤ C * R t x)
    (fail : ∀ D : ℝ, 0 < D → ∃ t ≤ 0, ∃ x, D < (1 + |t|) * K t x)
    (M : ℝ) (hM : 0 < M) : ∃ t < 0, ∃ x, M < -t * R t x := by
  obtain ⟨t,ht,x,hx⟩ := fail (B + C*M) (by positivity)
  rw [abs_of_nonpos ht] at hx
  have hh := mul_le_mul_of_nonneg_left (pinch t ht x) (neg_nonneg.mpr ht)
  have h : M < -t * R t x := by
    apply lt_of_mul_lt_mul_left _ hC.le
    linarith [bd t ht x]
  exact ⟨t, lt_of_le_of_ne ht (by intro e; rw [e] at h; linarith), x, h⟩

private theorem move_factor {d A Q b z : ℝ} (hd : 0 < d) (hQ : 0 < Q)
    (large : A + A/d < b*Q) (shift : -A ≤ z*Q) (hA : 0 < A) :
    0 < b + z ∧ b ≤ (1+d)*(b+z) := by
  have hgap : A < b*Q := (lt_add_of_pos_right A (div_pos hA hd)).trans large
  constructor
  · apply lt_of_mul_lt_mul_right _ hQ.le
    linarith
  · apply le_of_mul_le_mul_right _ hQ
    have hh := mul_lt_mul_of_pos_right large hd
    rw [add_mul, div_mul_cancel₀ A hd.ne'] at hh
    linarith [mul_le_mul_of_nonneg_left shift (show 0 ≤ 1+d by positivity)]

/-- For arbitrary window size A and relative tolerance η, find a spacetime
center of curvature Q > 0 such that the rescaled scalar is at most 1+η on
the entire two-sided window. Both original time endpoints lie strictly outside. -/
theorem two_sided_selection {B : ℝ}
    (nonneg : ∀ t ≤ 0, ∀ x, 0 ≤ R t x)
    (bd : ∀ t ≤ 0, ∀ x, R t x ≤ B)
    (unbounded : ∀ M : ℝ, 0 < M → ∃ t < 0, ∃ x, M < -t * R t x)
    {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    ∃ T t : ℝ, ∃ x : X, 0 < R t x ∧ A < (t-T)*R t x ∧ A < -t*R t x ∧
      ∀ s : ℝ, |s| ≤ A → T < t+s/R t x ∧ t+s/R t x < 0 ∧
        ∀ y : X, R (t+s/R t x) y ≤ (1+η)*R t x := by
  let d := min (1:ℝ) (η/8)
  have hd : 0 < d := lt_min one_pos (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : d ≤ η/8 := min_le_right _ _
  have cube : (1+d)^3 ≤ 1+η := by
    nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hd1)]
  let L := A + A/d
  have hL : A < L := lt_add_of_pos_right A (div_pos hA hd)
  have hL0 := hA.trans hL
  obtain ⟨u,hu,b,hb⟩ := unbounded (2*(1+d)*L) (by positivity)
  let T := 2*u
  have hT : T < 0 := by dsimp [T]; linarith
  let W (v : ℝ) (y : X) := (-v)*(v-T)*R v y
  let S := {r : ℝ | ∃ v ∈ Icc T 0, ∃ y : X, W v y = r}
  have mem : W u b ∈ S := ⟨u,⟨by dsimp [T]; linarith, hu.le⟩,b,rfl⟩
  have bdd : BddAbove S := by
    refine ⟨(-T)*(-T)*B, ?_⟩
    rintro r ⟨v,⟨hv,hv'⟩,y,rfl⟩
    exact mul_le_mul
      (mul_le_mul (neg_le_neg hv) (by linarith : v-T ≤ -T) (by linarith) (by linarith))
      (bd v hv' y) (nonneg v hv' y) (mul_nonneg (neg_pos.mpr hT).le (neg_pos.mpr hT).le)
  have base : (-T) * L * (1+d) < sSup S := by
    apply lt_of_lt_of_le _ (le_csSup bdd mem)
    dsimp [W,T]
    linarith [mul_lt_mul_of_pos_left hb (neg_pos.mpr hu)]
  have sup_pos : 0 < sSup S :=
    lt_trans (by have := neg_pos.mpr hT; positivity) base
  have hd' : 0 < 1+d := by positivity
  have approx : sSup S / (1+d) < sSup S := by
    rw [div_lt_iff₀ hd']
    nlinarith
  obtain ⟨w,⟨t,⟨ht,ht'⟩,x,rfl⟩,hw⟩ := exists_lt_of_lt_csSup ⟨_,mem⟩ approx
  have big : (-T)*L < W t x := lt_trans ((lt_div_iff₀ hd').mpr base) hw
  have hn := nonneg t ht' x
  have left : L < (t-T)*R t x := by
    apply lt_of_mul_lt_mul_left _ (neg_pos.mpr hT).le
    dsimp [W] at big
    linarith [mul_nonneg (show 0 ≤ t-T by linarith)
      (mul_nonneg (show 0 ≤ t-T by linarith) hn)]
  have right : L < -t*R t x := by
    apply lt_of_mul_lt_mul_left _ (neg_pos.mpr hT).le
    dsimp [W] at big
    linarith [mul_nonneg (sq_nonneg t) hn]
  have hx : 0 < R t x := lt_of_le_of_ne hn (by
    intro he
    rw [← he, mul_zero] at left
    linarith)
  refine ⟨T,t,x,hx,hL.trans left,hL.trans right,?_⟩
  intro s hs
  obtain ⟨ha,hb'⟩ := abs_le.mp hs
  let z := s/R t x
  have hz : z * R t x = s := div_mul_cancel₀ _ hx.ne'
  obtain ⟨h₁,k₁⟩ := move_factor hd hx left (z := z) (by rw [hz]; exact ha) hA
  obtain ⟨h₂,k₂⟩ := move_factor hd hx right (z := -z) (by rw [neg_mul,hz]; linarith) hA
  have p : T < t+z := by linarith
  have q : t+z < 0 := by linarith
  refine ⟨p,q,?_⟩
  intro y
  have member : W (t+z) y ∈ S := ⟨_,⟨p.le,q.le⟩,y,rfl⟩
  have hupp := (le_csSup bdd member).trans ((div_lt_iff₀ hd').mp hw).le
  have prod : (-t)*(t-T) ≤ ((1+d)*(-(t+z)))*((1+d)*(t+z-T)) :=
    mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr ht) (by have := neg_pos.mpr q; positivity)
  have wpos := mul_pos (neg_pos.mpr q) (sub_pos.mpr p)
  apply le_of_mul_le_mul_left _ wpos
  change W (t+z) y ≤ _
  calc
    _ ≤ W t x * (1+d) := hupp
    _ ≤ (((1+d)*(-(t+z)))*((1+d)*(t+z-T)))* R t x * (1+d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right prod hn) hd'.le
    _ = (-(t+z))*(t+z-T)*((1+d)^3*R t x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cube hn) wpos.le

end AncientKRF
