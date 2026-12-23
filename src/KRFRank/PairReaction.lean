import KRFRank.PairCurvature
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Curvature reaction in a unitary frame on a complex surface -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 2400000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

def minor (T : V → V → V → V → ℝ) (J : V →ₗ[ℝ] V) (x y : V) : ℝ :=
  T x y x y * T x (J y) x (J y) - (T x y x (J y))^2

def reaction4 (T : V → V → V → V → ℝ) (e : Fin 4 → V) (x u y v : V) : ℝ :=
  ∑ f, ∑ i,
    (T x (e i) u (e f) * T y (e i) v (e f) - T x (e i) u (e f) * T v (e i) y (e f) +
    (T x (e i) y (e f) * T u (e i) v (e f) - T x (e i) v (e f) * T u (e i) y (e f)))

include h

/-- Hamilton's quadratic term on r x∧Jx − s y∧Jy, for an adapted frame. -/
theorem reaction4_difference (x y : V) (r s : ℝ) :
    r^2 * reaction4 T ![x,J x,y,J y] x (J x) x (J x) +
    s^2 * reaction4 T ![x,J x,y,J y] y (J y) y (J y) -
    2*r*s * reaction4 T ![x,J x,y,J y] x (J x) y (J y) =
      (r*bisec T J x x - s*bisec T J x y)^2 +
      (s*bisec T J y y - r*bisec T J x y)^2 +
      2*(r*T x (J x) x y - s*T y (J y) x y)^2 +
      2*(r*T x (J x) x (J y) - s*T y (J y) x (J y))^2 +
      4*(r+s)^2 * minor T J x y := by
  rw [h.b_sectional x y]
  unfold bisec
  have hd (u z w : V) : T u u z w = 0 := by linarith only [h.skew u u z w]
  have hd' (u z w : V) : T z w u u = 0 := (h.pair _ _ _ _).trans (hd _ _ _)
  have hl (z w : V) : T z w y x = -T z w x y := by rw [h.pair,h.skew y x,h.pair x y]
  have hl' (z w : V) : T z w y (J x) = T z w x (J y) := by
    rw [h.pair,h.exchange x y,h.pair x (J y)]
  have e₀ : ![x,J x,y,J y] 0 = x := rfl
  have e₁ : ![x,J x,y,J y] 1 = J x := rfl
  have e₂ : ![x,J x,y,J y] 2 = y := rfl
  have e₃ : ![x,J x,y,J y] 3 = J y := rfl
  simp only [reaction4,Fin.sum_univ_four,e₀,e₁,e₂,e₃]
  simp only [h.invariant,h.last_invariant,h.moveJ,h.moveJ_last,
    hd,hd',h.skew y x,h.exchange x y,hl,hl',
    h.pair x y x (J x),h.pair x y y (J y),h.pair x (J y) x (J x),
    h.pair x (J y) y (J y),h.pair x (J y) x y,
    neg_neg,mul_zero,zero_mul,zero_add,add_zero,sub_zero,zero_sub,minor]
  ring

end AncientKRF.KahlerIdentities
end
