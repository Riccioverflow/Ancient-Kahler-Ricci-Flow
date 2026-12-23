import KRFRank.HolPolar
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Reaction on a maximizing complex line -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 800000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)


private theorem quartic_max {a b c d e f : ℝ}
    (hp : ∀ r : ℝ, a + r^4*b + 2*r^2*c + 4*r^2*d + 4*r*e +
      4*r^3*f ≤ a*(1+r^2)^2) : e = 0 := by
  have hm : IsLocalMax (fun r : ℝ => a + r^4*b + 2*r^2*c + 4*r^2*d + 4*r*e +
      4*r^3*f - a*(1+r^2)^2) 0 := by
    filter_upwards with r
    simpa only [zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero,one_pow,mul_one,sub_self,
      sub_nonpos] using hp r
  have i := hasDerivAt_id' (0:ℝ)
  have j := i.pow 2
  have he := hm.hasDerivAt_eq_zero
    ((((((((i.pow 4).mul_const b).const_add a).add ((j.const_mul 2).mul_const c)).add
       ((j.const_mul 4).mul_const d)).add ((i.const_mul 4).mul_const e)).add
       (((i.pow 3).const_mul 4).mul_const f)).sub ((((j.const_add 1).pow 2).const_mul a)))
  norm_num at he
  exact he

include h hom
theorem hol_mixed {x y : V}
    (hp : ∀ r : ℝ, bisec T J (x+r • y) (x+r • y) ≤ bisec T J x x * (1+r^2)^2) :
    T x (J x) x (J y) = 0 := by
  apply quartic_max (a := bisec T J x x) (b := bisec T J y y) (c := bisec T J x y)
    (d := T x (J y) x (J y)) (f := T y (J y) x (J y))
  intro r
  rw [← h.hol_pencil hom]
  exact hp r

theorem hol_reaction_le {x y : V}
    (hp : ∀ r : ℝ, bisec T J (x+r • y) (x+r • y) ≤ bisec T J x x * (1+r^2)^2)
    (hq : ∀ r : ℝ, bisec T J (x+r • J y) (x+r • J y) ≤ bisec T J x x * (1+r^2)^2) :
    reaction4 T ![x,J x,y,J y] x (J x) x (J x) ≤
      (bisec T J x x)^2 + 2 * (bisec T J x y)^2 := by
  have h₁ := h.hol_mixed hom hp
  have h₂ := h.hol_mixed hom hq
  rw [h.square,h.neg₄,neg_eq_zero] at h₂
  have he := h.reaction4_difference x y 1 0
  simp only [h₁,h₂,zero_pow (by decide : 2 ≠ 0),one_pow,zero_mul,mul_zero,
    one_mul,sub_zero,zero_sub,add_zero,neg_sq] at he
  rw [he,h.b_sectional x y,minor]
  linarith only [sq_nonneg (T x y x y - T x (J y) x (J y)),sq_nonneg (T x y x (J y))]

end AncientKRF.KahlerIdentities
end
