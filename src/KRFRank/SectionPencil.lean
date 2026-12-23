import KRFRank.PairPositive

/-! # Null planes and differences of holomorphic lines -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 800000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)


include h

theorem difference_opposite (x y : V) :
    difference T J (x+y) (x-y) = 16 * T x (J y) x (J y) := by
  have hs (z w : V) :
      T (x+y) (J (x+y)) z w - T (x-y) (J (x-y)) z w = 4 * T x (J y) z w := by
    simp only [sub_eq_add_neg,map_add,map_neg,h.add,h.add₂,h.neg₁,h.neg₂,h.exchange x y]
    ring
  have ha := hs (x+y) (J (x+y))
  have hb := hs (x-y) (J (x-y))
  rw [h.pair (x-y) _ (x+y), h.pair x (J y)] at ha
  rw [h.pair x (J y)] at hb
  unfold difference bisec
  linarith only [ha,hb,hs x (J y)]

theorem difference_section (x y : V) :
    difference T J (x+J y) (x-J y) = 16 * T x y x y := by
  rw [h.difference_opposite,h.square,h.neg₂,h.neg₄,neg_neg]

theorem section_of_difference (hd : ∀ u v, 0 ≤ difference T J u v) (x y : V) :
    0 ≤ T x y x y := by
  have he := hd (x+J y) (x-J y)
  rw [h.difference_section] at he
  linarith only [he]

include hom

theorem section_pencil (x y : V) (a b : ℝ) :
    T x (a • y + b • J y) x (a • y + b • J y) =
      a^2 * T x y x y + 2*a*b * T x y x (J y) + b^2 * T x (J y) x (J y) := by
  rw [h.add₂,h.smul_second hom,h.smul_second hom,
    h.pair x y x (a • y + b • J y),h.pair x (J y) x (a • y + b • J y),
    h.add₂,h.add₂,h.smul_second hom,h.smul_second hom,h.smul_second hom,
    h.smul_second hom,h.pair x (J y) x y]
  ring

theorem pencil_minor (hp : ∀ z w, 0 ≤ T z w z w) (x y : V) : 0 ≤ minor T J x y := by
  have q (r : ℝ) : 0 ≤ T x y x y * (r*r) +
      2 * T x y x (J y) * r + T x (J y) x (J y) := by
    have he := hp x (r • y + (1 : ℝ) • J y)
    rw [h.section_pencil hom] at he
    linarith only [he]
  have hi := discrim_le_zero q
  unfold discrim at hi
  unfold minor
  linarith only [hi]

theorem zero_pencil {x y : V} (hm : minor T J x y = 0) :
    ∃ a b : ℝ, 0 < a^2 + b^2 ∧ T x (a • y + b • J y) x (a • y + b • J y) = 0 := by
  by_cases he : T x y x y = 0
  · exact ⟨1,0,by norm_num,by simp [he]⟩
  refine ⟨-T x y x (J y),T x y x y,by positivity,?_⟩
  rw [h.section_pencil hom]
  unfold minor at hm
  linear_combination T x y x y * hm

end AncientKRF.KahlerIdentities
end
