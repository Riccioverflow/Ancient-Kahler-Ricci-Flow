import KRFRank.TwoLines

/-! # Curvature of a finite real sum of bivectors in the span of two lines -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 800000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)


include h hom

theorem sum_representation (x y : V)
    (span : ∀ z : V, ∃ a b c d : ℝ, a • x + b • J x + c • y + d • J y = z)
    (n : ℕ) (l : Fin n → ℝ) (v w : Fin n → V) :
    ∃ U W : V, ∃ r s : ℝ, ∀ z t : V,
      (∑ i, l i * T (v i) (w i) z t) = r*T U (J U) z t + s*T W (J W) z t := by
  choose a b c d he using span
  let A (i : Fin n) := a (v i)*b (w i)-b (v i)*a (w i)
  let B (i : Fin n) := c (v i)*d (w i)-d (v i)*c (w i)
  let P (i : Fin n) := a (v i)*c (w i)-c (v i)*a (w i)+b (v i)*d (w i)-d (v i)*b (w i)
  let Q (i : Fin n) := a (v i)*d (w i)-d (v i)*a (w i)-b (v i)*c (w i)+c (v i)*b (w i)
  obtain ⟨U,W,r,s,hr⟩ := h.lines_representation hom x y
    (∑ i, l i * A i) (∑ i, l i * B i) (∑ i, l i * P i) (∑ i, l i * Q i)
  refine ⟨U,W,r,s,fun z t => ?_⟩
  rw [← hr]
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have H := h.expand_four hom x y z t (a (v i)) (b (v i)) (c (v i)) (d (v i))
    (a (w i)) (b (w i)) (c (w i)) (d (w i))
  rw [he,he] at H
  rw [H]
  dsimp only [A,B,P,Q]
  ring

theorem span_operator (bk : NonnegBK T J) (hd : ∀ u v, 0 ≤ difference T J u v) (x y : V)
    (span : ∀ z : V, ∃ a b c d : ℝ, a • x + b • J x + c • y + d • J y = z)
    (n : ℕ) (l : Fin n → ℝ) (v w : Fin n → V) :
    0 ≤ ∑ i, ∑ j, l i * l j * T (v i) (w i) (v j) (w j) := by
  obtain ⟨U,W,r,s,hr⟩ := h.sum_representation hom x y span n l v w
  have hi (i : Fin n) : (∑ j, l i * l j * T (v i) (w i) (v j) (w j)) =
      r * (l i * T (v i) (w i) U (J U)) + s * (l i * T (v i) (w i) W (J W)) := by
    have he := hr (v i) (w i)
    rw [h.pair U (J U),h.pair W (J W)] at he
    simp_rw [h.pair (v i) (w i) (v _) (w _),mul_assoc (l i),← Finset.mul_sum,he]
    ring
  simp_rw [hi,Finset.sum_add_distrib,← Finset.mul_sum,hr]
  have hb := h.two_lines hom bk hd U W r s
  unfold bisec at hb
  rw [h.pair W (J W) U (J U)]
  linarith only [hb]

end AncientKRF.KahlerIdentities
end
