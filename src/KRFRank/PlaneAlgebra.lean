import KRFRank.Polarization

/-! # Curvature in the span of two complex lines -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 650000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

include h hom

theorem expand_four (u v z w : V) (a b c d e f k l : ℝ) :
    T (a • u + b • J u + c • v + d • J v) (e • u + f • J u + k • v + l • J v) z w =
      (a*f-b*e) * T u (J u) z w + (c*l-d*k) * T v (J v) z w +
      (a*k-c*e+b*l-d*f) * T u v z w + (a*l-d*e-b*k+c*f) * T u (J v) z w := by
  have hd (x : V) : T x x z w = 0 := by linarith only [h.skew x x z w]
  simp only [h.add,h.add₂,hom,h.smul_second hom,hd,h.invariant,
    h.skew (J u) u,h.skew (J v) v,h.skew (J v) u,h.moveJ u v,
    h.exchange u v,h.skew v u]
  ring

theorem expand_four_of_real_null (bk : NonnegBK T J) {u v : V}
    (hn : bisec T J u v = 0) (hr : T u v u v = 0) (hi : T u v u (J v) = 0)
    (a b c d e f k l A B C D E F K L : ℝ) :
    T (a • u + b • J u + c • v + d • J v) (e • u + f • J u + k • v + l • J v)
      (A • u + B • J u + C • v + D • J v) (E • u + F • J u + K • v + L • J v) =
      (a*f-b*e) * (A*F-B*E) * bisec T J u u + (c*l-d*k) * (C*L-D*K) * bisec T J v v := by
  have hn' := (h.b_symm v u).trans hn
  have h₁ : T u v u (J u) = 0 := by
    have he := h.bisec_null hom bk hn' (J u)
    rwa [h.square,h.neg₂,h.skew v u,neg_neg] at he
  have h₂ : T u (J v) u (J u) = 0 := (h.exchange v u _ _).trans (h.bisec_null hom bk hn' u)
  have h₃ : T u v v (J v) = 0 := by
    have he := h.bisec_null hom bk hn (J v)
    rwa [h.square,h.neg₂,neg_eq_zero] at he
  have h₄ : T u (J v) v (J v) = 0 := h.bisec_null hom bk hn v
  have h₅ := (h.b_sectional u v).symm.trans hn
  rw [hr,zero_add] at h₅
  have h₆ := (h.pair u (J v) u v).trans hi
  have h₇ := (h.pair u (J u) u v).trans h₁
  have h₈ := (h.pair u (J u) u (J v)).trans h₂
  have h₉ := (h.pair v (J v) u v).trans h₃
  have h₁₀ := (h.pair v (J v) u (J v)).trans h₄
  unfold bisec at hn hn' ⊢
  rw [h.expand_four hom,h.pair u (J u),h.pair v (J v),h.pair u v,h.pair u (J v)]
  simp only [h.expand_four hom,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,hn,hn',hr,hi]
  ring

end AncientKRF.KahlerIdentities
end
