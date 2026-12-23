import KRFRank.PairPositive

/-! # Writing a real (1,1) bivector on a complex two-plane as a sum of two lines -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 800000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)


include h hom

theorem two_lines (bk : NonnegBK T J) (hd : ∀ u v, 0 ≤ difference T J u v)
    (u v : V) (r s : ℝ) :
    0 ≤ r^2 * bisec T J u u + s^2 * bisec T J v v + 2*r*s * bisec T J u v := by
  rcases le_or_gt 0 (r*s) with h₁|h₁
  · rw [mul_assoc 2 r s]
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (bk u u))
      (mul_nonneg (sq_nonneg _) (bk v v))) (mul_nonneg (mul_nonneg (by norm_num) h₁) (bk u v))
  have he := hd (Real.sqrt |r| • u) (Real.sqrt |s| • v)
  rw [h.difference_smul hom,Real.sq_sqrt (abs_nonneg r),Real.sq_sqrt (abs_nonneg s),
    sq_abs,sq_abs,mul_assoc 2 |r|,← abs_mul,abs_of_neg h₁] at he
  linarith only [he]

theorem line_shift (x y : V) (u v : ℝ) (z w : V) :
    T (x + u • y + v • J y) (J (x + u • y + v • J y)) z w =
      T x (J x) z w + (u^2+v^2)*T y (J y) z w - 2*v*T x y z w + 2*u*T x (J y) z w := by
  have he := h.expand_four hom x y z w 1 0 u v 0 1 (-v) u
  simp only [one_smul,zero_smul,zero_add,add_zero] at he
  rw [show J (x + u • y + v • J y) = J x + (-v) • y + u • J y by
    simp only [map_add,map_smul,h.square,smul_neg,neg_smul]
    abel,he]
  ring

theorem lines_of_pivot (x y : V) (a b p q : ℝ) (ha : a ≠ 0) :
    ∃ U W : V, ∃ r s : ℝ, ∀ z w : V, a*T x (J x) z w + b*T y (J y) z w +
        p*T x y z w + q*T x (J y) z w = r*T U (J U) z w + s*T W (J W) z w := by
  let u := q / (2*a)
  let v := -p / (2*a)
  have hu : 2*a*u = q := mul_div_cancel₀ _ (by positivity)
  have hv : 2*a*v = -p := mul_div_cancel₀ _ (by positivity)
  refine ⟨x + u • y + v • J y,y,a,b-a*(u^2+v^2),fun z w => ?_⟩
  rw [h.line_shift hom]
  linear_combination -T x (J y) z w * hu + T x y z w * hv

theorem lines_representation (x y : V) (a b p q : ℝ) :
    ∃ U W : V, ∃ r s : ℝ, ∀ z w : V, a*T x (J x) z w + b*T y (J y) z w +
        p*T x y z w + q*T x (J y) z w = r*T U (J U) z w + s*T W (J W) z w := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · refine ⟨x + (q/4) • y + (-p/4) • J y, x + (-q/4) • y + (p/4) • J y, 1, -1,
        fun z w => ?_⟩
      rw [ha,hb,h.line_shift hom,h.line_shift hom]
      ring
    obtain ⟨U,W,r,s,he⟩ := h.lines_of_pivot hom y x b a (-p) q hb
    refine ⟨U,W,r,s,fun z w => ?_⟩
    rw [← he,h.skew y x,h.exchange x y]
    ring
  exact h.lines_of_pivot hom x y a b p q ha

end AncientKRF.KahlerIdentities
end
