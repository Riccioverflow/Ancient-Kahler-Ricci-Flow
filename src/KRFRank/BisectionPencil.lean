import KRFRank.MixedJacobi

/-! # Second variations in both arguments of a bisectional curvature -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 1400000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

def vertical (T : V → V → V → V → ℝ) (J : V →ₗ[ℝ] V) (u v a b : V) : ℝ :=
  bisec T J v a + bisec T J u b + 4 * T u (J a) v (J b)

include h
theorem bisection_pencil (u v a b : V) :
    bisec T J (u+a) (v+b) + bisec T J (u-a) (v-b) =
    2 * (bisec T J u v + bisec T J a b + vertical T J u v a b) := by
  rw [h.b_add,h.b_sub,h.b_symm u (v+b),h.b_symm a (v+b),
    h.b_symm u (v-b),h.b_symm a (v-b),h.b_add,h.b_add,h.b_sub,h.b_sub,
    h.b_symm v u,h.b_symm b u,h.b_symm b a]
  unfold vertical
  linarith only [h.polarization u a v b]

theorem vertical_average (u v a b : V) :
    vertical T J u v a b + vertical T J u v (J a) (-J b) =
    2 * (bisec T J v a + bisec T J u b - 2 * antiPart T J u v a b) := by
  unfold vertical antiPart
  rw [h.b_J_right,show -J b = J (-b) by rw [map_neg],h.b_J_right,h.square,h.square,
    neg_neg,h.neg₂]
  have hh : bisec T J u (-b) = bisec T J u b := by
    rw [bisec,bisec,map_neg,h.neg₃,h.neg₄,neg_neg]
  rw [hh]
  ring

include hom
theorem null_vertical {u v : V} (hb : NonnegBK T J) (hn : bisec T J u v = 0)
    (a b : V) : 0 ≤ vertical T J u v a b := by
  have hh (t : ℝ) : 0 ≤ bisec T J a b + t^2 * vertical T J u v a b := by
    have hp := add_nonneg (hb (t • u+a) (t • v+b)) (hb (t • u-a) (t • v-b))
    rw [h.bisection_pencil,h.bisec_smul hom,h.b_symm u (t • v),h.bisec_smul hom,
      h.b_symm v u,hn] at hp
    unfold vertical at hp ⊢
    rw [h.bisec_smul hom,h.bisec_smul hom,hom,h.pair u (J a) (t • v),hom,h.pair v (J b)] at hp
    linarith only [hp]
  by_contra! hl
  let s := bisec T J a b / (-vertical T J u v a b) + 1
  have hs : 1 ≤ s := le_add_of_nonneg_left (div_nonneg (hb a b) (neg_nonneg.mpr hl.le))
  have he : (s-1)*(-vertical T J u v a b) = bisec T J a b := by
    dsimp [s]
    rw [add_sub_cancel_right,div_mul_cancel₀ _ (by linarith)]
  have ht : s-1 < s^2 := by nlinarith
  linarith only [he,hh s,mul_lt_mul_of_pos_right ht (neg_pos.mpr hl)]

end AncientKRF.KahlerIdentities
end
