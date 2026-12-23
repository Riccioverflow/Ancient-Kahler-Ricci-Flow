import KRFRank.AntiTrace

/-! # Vanishing of the complex linear part on an entire pair of directions -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 1400000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

include h

theorem line_pair (u v a b : V) :
    linePart T J u v a b = linePart T J v u b a := by
  rw [linePart,linePart,h.pair u a v b,h.pair u (J a) v (J b)]

theorem line_zero {u v : V} (he : ∀ a b, linePart T J u v a b = 0) (a b : V) :
    T a b u v = 0 ∧ T a b u (J v) = 0 := by
  have ha := h.line_skew u v a b
  have hb := h.line_skew u (J v) a b
  rw [h.line_turn,h.line_turn,he,he] at hb
  rw [he,he] at ha
  rw [h.pair a b u v,h.pair a b u (J v)]
  constructor <;> linarith only [ha,hb]

include hom
theorem line_zero_of_sum {ι : Type*} [Fintype ι] (e : Module.Basis ι ℝ V) {u v : V}
    (hs : (∑ i, ∑ j, linePart T J u v (e i) (e j)^2) ≤ 0) (a b : V) :
    linePart T J u v a b = 0 := by
  have hp (i : ι) : 0 ≤ ∑ j, linePart T J u v (e i) (e j)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he := hs.antisymm (Finset.sum_nonneg (fun i _ => hp i))
  have hr (i) : h.lineRow hom u v (e i) = 0 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp he i (Finset.mem_univ _)
    apply e.ext
    intro j
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hh j
      (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp hz
  have ht : h.lineRow hom v u b = 0 := by
    apply e.ext
    intro i
    change linePart T J v u b (e i) = 0
    rw [h.line_pair]
    exact DFunLike.congr_fun (hr i) b
  rw [h.line_pair]
  exact DFunLike.congr_fun ht a

end AncientKRF.KahlerIdentities
end
