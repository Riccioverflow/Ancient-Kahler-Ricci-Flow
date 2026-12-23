import KRFSplitting.Null

/-! # The curvature in a null holomorphic direction -/

noncomputable section
namespace AncientKRF.KahlerIdentities

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

include h

theorem opposite (x y : V) :
    bisec T J (x+y) (x-y) =
    bisec T J x x + bisec T J y y + 2 * bisec T J x y - 4 * T x (J y) x (J y) := by
  rw [h.b_add, h.b_symm x (x-y), h.b_symm y (x-y), h.b_sub, h.b_sub, h.b_symm y x,
    h.pair x (J y) (x-y)]
  have aux : T (x-y) (J (x-y)) x (J y) =
      T x (J x) x (J y) + T y (J y) x (J y) - 2 * T x (J y) x (J y) := by
    rw [sub_eq_add_neg, map_add, map_neg, h.add, h.neg₁, h.add₂, h.add₂,
      h.neg₂, h.neg₂, h.exchange y x]
    ring
  rw [aux, h.pair x (J x) x (J y), h.pair y (J y) x (J y)]
  ring

omit h in
private theorem leading_nonneg (a b : ℝ) (hh : ∀ s : ℝ, 0 ≤ b + s^2 * a) :
    0 ≤ a := by
  by_contra! hn
  let s := b / (-a) + 1
  have hb : 0 ≤ b := by simpa using hh 0
  have hs : 1 ≤ s := le_add_of_nonneg_left (div_nonneg hb (neg_nonneg.mpr hn.le))
  have eq : (s-1) * (-a) = b := by
    dsimp [s]
    rw [add_sub_cancel_right, div_mul_cancel₀ _ (by linarith)]
  have hbig : s - 1 < s^2 := by nlinarith
  linarith only [eq, hh s, mul_lt_mul_of_pos_right hbig (neg_pos.mpr hn)]

include hom

theorem null_bisect_le (bk : NonnegBK T J) {x : V} (hn : bisec T J x x = 0) (y : V) :
    2 * T x (J y) x (J y) ≤ bisec T J x y := by
  have ha : 0 ≤ 2 * bisec T J x y - 4 * T x (J y) x (J y) := by
    apply leading_nonneg _ (bisec T J y y)
    intro s
    have pos := bk (s • x + y) (s • x - y)
    rw [h.opposite, h.bisec_smul hom, h.b_symm x (s • x), h.bisec_smul hom, hn,
      h.bisec_smul hom, hom, h.pair x (J y) (s • x), hom] at pos
    linarith only [pos]
  linarith only [ha]

theorem null_section (bk : NonnegBK T J) {x : V} (hn : bisec T J x x = 0) (y : V) :
    T x y x y = T x (J y) x (J y) := by
  have hy := h.null_bisect_le hom bk hn (J y)
  rw [h.square, h.neg₂, h.neg₄, h.b_J_right] at hy
  linarith only [hy, h.b_sectional x y, h.null_bisect_le hom bk hn y]

theorem null_mixed (bk : NonnegBK T J) {x : V} (hn : bisec T J x x = 0) (y z : V) :
    T x y x z = T x (J y) x (J z) := by
  have expand (u v : V) : T x (u+v) x (u+v) =
      T x u x u + T x v x v + 2 * T x u x v := by
    rw [h.add₂, h.pair x u x (u+v), h.pair x v x (u+v), h.add₂, h.add₂,
      h.pair x v x u]
    ring
  have eq := h.null_section hom bk hn (y+z)
  rw [map_add, expand, expand] at eq
  linarith only [eq, h.null_section hom bk hn y, h.null_section hom bk hn z]

/-- A summand of Hamilton's reaction in the holomorphic plane of x. -/
theorem null_reaction (bk : NonnegBK T J) {x : V} (hn : bisec T J x x = 0) (y z : V) :
    T x y (J x) z * T x y (J x) z - T x y (J x) z * T (J x) y x z +
    (T x y x z * T (J x) y (J x) z - T x y (J x) z * T (J x) y x z) =
      (T x y x z)^2 + 3 * (T x y (J x) z)^2 := by
  have eq := h.null_mixed hom bk hn y (J z)
  rw [h.square, h.neg₄] at eq
  rw [h.moveJ x y x z, h.moveJ x y (J x) z, h.moveJ_last, h.moveJ_last,
    ← h.null_mixed hom bk hn y z, eq]
  ring

end AncientKRF.KahlerIdentities
end
