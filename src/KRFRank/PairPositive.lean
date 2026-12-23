import KRFRank.PairReaction

/-! # The reaction is strictly inward on a negative test -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 800000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

include h hom

theorem difference_smul (a b : ℝ) (x y : V) :
    difference T J (a • x) (b • y) =
      (a^2)^2 * bisec T J x x + (b^2)^2 * bisec T J y y -
      2*a^2*b^2 * bisec T J x y := by
  unfold difference
  rw [h.bisec_smul hom,h.b_symm x (a • x),h.bisec_smul hom,
    h.bisec_smul hom b y (b • y),h.b_symm y (b • y),h.bisec_smul hom,
    h.bisec_smul hom,h.b_symm x (b • y),h.bisec_smul hom,h.b_symm y x]
  ring

theorem minor_smul (a b : ℝ) (x y : V) :
    minor T J (a • x) (b • y) = (a*b)^4 * minor T J x y := by
  have he (u v : V) : T (a • x) (b • u) (a • x) (b • v) =
      (a*b)^2 * T x u x v := by
    rw [hom,h.smul_second hom,h.pair x u,hom,h.smul_second hom,h.pair x v]
    ring
  unfold minor
  rw [map_smul,he,he,he]
  ring

theorem reaction4_bound (bk : NonnegBK T J) (x y : V) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : difference T J (a • x) (b • y) ≤ 0) :
    (difference T J (a • x) (b • y))^2 ≤ (a^4 + b^4) *
      ((a^2)^2 * reaction4 T ![x,J x,y,J y] x (J x) x (J x) +
       (b^2)^2 * reaction4 T ![x,J x,y,J y] y (J y) y (J y) -
       2*a^2*b^2 * reaction4 T ![x,J x,y,J y] x (J x) y (J y)) := by
  have hm : 0 ≤ minor T J (a • x) (b • y) :=
    sub_nonneg.mpr (h.mixed_minor hom bk hd)
  rw [h.minor_smul hom] at hm
  have hm' := nonneg_of_mul_nonneg_right hm (by positivity)
  rw [h.reaction4_difference, h.difference_smul hom]
  let U := a^2 * bisec T J x x - b^2 * bisec T J x y
  let W := b^2 * bisec T J y y - a^2 * bisec T J x y
  refine le_trans (b := (a^4 + b^4) * (U^2 + W^2)) ?_ ?_
  · have hp := sq_nonneg (b^2 * U - a^2 * W)
    dsimp only [U,W] at hp ⊢
    linarith only [hp]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))

theorem boost (x y : V) (t : ℝ) :
    difference T J (x + t • y) (y + t • x) = (1-t^2)^2 * difference T J x y := by
  have hs (z w : V) :
      T (x + t • y) (J (x + t • y)) z w - T (y + t • x) (J (y + t • x)) z w =
        (1-t^2) * (T x (J x) z w - T y (J y) z w) := by
    simp only [map_add,map_smul,h.add,h.add₂,hom,h.smul_second hom,h.exchange x y]
    ring
  let X := x + t • y
  let Y := y + t • x
  have h1 (z : V) :
      bisec T J X z - bisec T J Y z = (1-t^2) * (bisec T J x z - bisec T J y z) := hs z (J z)
  have h2 (z : V) :
      bisec T J z X - bisec T J z Y = (1-t^2) * (bisec T J z x - bisec T J z y) := by
    rw [h.b_symm z X,h.b_symm z Y,h.b_symm z x,h.b_symm z y,h1]
  change difference T J X Y = _
  unfold difference
  have a := h1 X
  have b := h1 Y
  have c := congrArg ((1-t^2) * ·) (h2 x)
  have d := congrArg ((1-t^2) * ·) (h2 y)
  rw [h.b_symm Y X] at a
  rw [h.b_symm y x] at d
  linarith only [a,b,c,d]

end AncientKRF.KahlerIdentities
end
