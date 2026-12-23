import KRFRank.PairReaction

/-! # Recovering Kähler curvature from the holomorphic sectional quartic -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 800000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)


include h

theorem hol_add (x y : V) :
    bisec T J (x+y) (x+y) = bisec T J x x + bisec T J y y + 2 * bisec T J x y +
      4 * T x (J y) x (J y) + 4 * T x (J x) x (J y) + 4 * T y (J y) x (J y) := by
  rw [h.b_add,h.b_symm x (x+y),h.b_symm y (x+y),h.b_add,h.b_add,h.b_symm y x,
    h.pair x (J y) (x+y),map_add,h.add,h.add₂,h.add₂,h.exchange x y,
    h.pair x (J y) x (J x),h.pair x (J y) y (J y)]
  ring

theorem hol_opposite (x y : V) :
    bisec T J (x+y) (x+y) + bisec T J (x-y) (x-y) =
      2 * bisec T J x x + 2 * bisec T J y y + 4 * bisec T J x y +
      8 * T x (J y) x (J y) := by
  rw [sub_eq_add_neg,h.hol_add,h.hol_add]
  unfold bisec
  simp only [map_neg,h.neg₁,h.neg₂,h.neg₃,h.neg₄]
  ring

theorem hol_average (x y : V) :
    bisec T J (x+y) (x+y) + bisec T J (x-y) (x-y) +
    (bisec T J (x+J y) (x+J y) + bisec T J (x-J y) (x-J y)) =
      4 * bisec T J x x + 4 * bisec T J y y + 16 * bisec T J x y := by
  rw [h.hol_opposite,h.hol_opposite,h.b_J,h.b_J_right,h.b_J_right,
    h.square,h.neg₂,h.neg₄]
  linarith only [h.b_sectional x y]

theorem ext_of_hol {U : V → V → V → V → ℝ} (k : KahlerIdentities U J)
    (he : ∀ x : V, bisec T J x x = bisec U J x x) (x y z w : V) :
    T x y z w = U x y z w := by
  have hb (a b : V) : bisec T J a b = bisec U J a b := by
    have h₁ := h.hol_average a b
    simp only [he] at h₁
    linarith only [h₁,k.hol_average a b]
  have hm (a b c : V) : T a (J b) c (J c) = U a (J b) c (J c) := by
    have h₁ := h.b_add a b c
    simp only [hb] at h₁
    linarith only [h₁,k.b_add a b c]
  have h₁ := h.polarization x (J y) z (J w)
  rw [hm,hm] at h₁
  have h₂ := k.polarization x (J y) z (J w)
  rw [h.square y,h.square w,h.neg₂,h.neg₄] at h₁
  rw [h.square y,h.square w,k.neg₂ x y z (-w),k.neg₄] at h₂
  linarith only [h₁,h₂]

include hom

theorem hol_scale (a : ℝ) (x : V) : bisec T J (a • x) (a • x) = a^4 * bisec T J x x := by
  rw [h.bisec_smul hom,h.b_symm,h.bisec_smul hom]
  ring

theorem hol_pencil (x y : V) (r : ℝ) :
    bisec T J (x+r • y) (x+r • y) = bisec T J x x + r^4 * bisec T J y y +
      2 * r^2 * bisec T J x y + 4 * r^2 * T x (J y) x (J y) +
      4 * r * T x (J x) x (J y) + 4 * r^3 * T y (J y) x (J y) := by
  rw [h.hol_add,h.hol_scale hom,h.b_symm x (r • y),h.bisec_smul hom,h.b_symm y x,
    map_smul,h.smul_second hom,h.pair x (J y) x (r • J y),h.smul_second hom,
    h.pair x (J x) x (r • J y),h.smul_second hom,h.pair x (J y) x (J x),
    hom,h.smul_second hom,h.pair y (J y) x (r • J y),h.smul_second hom,h.pair x (J y) y (J y)]
  ring

end AncientKRF.KahlerIdentities
end
