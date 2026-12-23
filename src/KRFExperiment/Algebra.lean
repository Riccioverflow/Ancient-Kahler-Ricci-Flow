import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Pointwise Kähler curvature algebra

The convention in the revision is T(x,y,x,y) positive on a round sphere.
For the real Riemannian library we use T(x,y,z,w) = ⟪R(x,y)w,z⟫.
Only additivity and the indicated symmetries are used in the polarization
argument. In geometric applications the maps are real multilinear.
-/

namespace AncientKRF
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure KahlerIdentities (T : V → V → V → V → ℝ) (J : V →ₗ[ℝ] V) : Prop where
  square : ∀ x, J (J x) = -x
  add : ∀ x y z u v, T (x+y) z u v = T x z u v + T y z u v
  skew : ∀ x y z w, T x y z w = -T y x z w
  pair : ∀ x y z w, T x y z w = T z w x y
  cyclic : ∀ x y z w, T x y z w + T y z x w + T z x y w = 0
  invariant : ∀ x y z w, T (J x) (J y) z w = T x y z w

def bisec (T : V → V → V → V → ℝ) (J : V →ₗ[ℝ] V) (x y : V) : ℝ :=
  T x (J x) y (J y)

def NonnegBK (T : V → V → V → V → ℝ) (J : V →ₗ[ℝ] V) : Prop :=
  ∀ x y, 0 ≤ bisec T J x y

namespace KahlerIdentities

variable {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
variable (h : KahlerIdentities T J)
include h

theorem neg₁ (x y z w : V) : T (-x) y z w = -T x y z w := by
  have hz := h.add 0 0 y z w
  have hn := h.add x (-x) y z w
  rw [zero_add] at hz
  rw [add_neg_cancel] at hn
  linarith

theorem neg₂ (x y z w : V) : T x (-y) z w = -T x y z w := by
  rw [h.skew x (-y), h.neg₁, h.skew y x]; simp

theorem neg₃ (x y z w : V) : T x y (-z) w = -T x y z w := by
  rw [h.pair x y (-z), h.neg₁, h.pair z w]

theorem neg₄ (x y z w : V) : T x y z (-w) = -T x y z w := by
  rw [h.pair x y z (-w), h.neg₂, h.pair z w]

theorem add₂ (x y z u v : V) : T x (y+z) u v = T x y u v + T x z u v := by
  rw [h.skew x (y+z), h.add, h.skew y x, h.skew z x]
  ring

theorem moveJ (x y z w : V) : T (J x) y z w = -T x (J y) z w := by
  have key := h.invariant x (J y) z w
  rw [h.square, h.neg₂] at key
  linarith

theorem moveJ_last (x y z w : V) : T x y (J z) w = -T x y z (J w) := by
  rw [h.pair x y (J z), h.moveJ, h.pair z (J w)]

theorem last_invariant (x y z w : V) : T x y (J z) (J w) = T x y z w := by
  rw [h.pair, h.invariant, h.pair]

theorem exchange (x y z w : V) : T y (J x) z w = T x (J y) z w := by
  rw [h.skew, h.moveJ, neg_neg]

theorem b_symm (x y : V) : bisec T J x y = bisec T J y x :=
  h.pair _ _ _ _

theorem b_J (x y : V) : bisec T J (J x) y = bisec T J x y := by
  unfold bisec
  rw [h.square, h.neg₂, h.skew (J x) x, neg_neg]

theorem b_J_right (x y : V) : bisec T J x (J y) = bisec T J x y := by
  rw [h.b_symm, h.b_J, h.b_symm]

/-- This is the trace identity that fixes the factor of two between the
real scalar curvature and the full real-frame bisectional double sum. -/
theorem b_sectional (x y : V) :
    bisec T J x y = T x y x y + T x (J y) x (J y) := by
  have t := h.cyclic x (J x) y (J y)
  rw [h.moveJ x y, h.last_invariant y x, h.skew y x] at t
  unfold bisec
  linarith

theorem b_add (x z y : V) : bisec T J (x+z) y =
    bisec T J x y + bisec T J z y + 2 * T x (J z) y (J y) := by
  unfold bisec
  rw [map_add, h.add, h.add₂, h.add₂, h.exchange z x]
  ring

theorem b_sub (x z y : V) : bisec T J (x-z) y =
    bisec T J x y + bisec T J z y - 2 * T x (J z) y (J y) := by
  rw [sub_eq_add_neg, h.b_add]
  unfold bisec
  rw [map_neg, h.neg₁, h.neg₂, h.neg₂ x]
  ring

/-- One polarization, using positivity on x ± z. -/
theorem one_slot (bk : NonnegBK T J) (x z y : V) :
    2 * |T x (J z) y (J y)| ≤ bisec T J x y + bisec T J z y := by
  have l := bk (x+z) y
  have r := bk (x-z) y
  rw [h.b_add] at l
  rw [h.b_sub] at r
  rcases le_total 0 (T x (J z) y (J y)) with t|t
  · rw [abs_of_nonneg t]; linarith
  · rw [abs_of_nonpos t]; linarith

theorem polarization (x z y w : V) :
    T x (J z) (y+w) (J (y+w)) - T x (J z) (y-w) (J (y-w)) =
    4 * T x (J z) y (J w) := by
  rw [h.pair x (J z) (y+w), h.pair x (J z) (y-w), h.pair x (J z) y]
  rw [sub_eq_add_neg y w, map_add, map_add, map_neg, h.add, h.add y (-w)]
  simp only [h.add₂, h.neg₁, h.neg₂, h.exchange w y]
  ring

/-- Double polarization. Only the four diagonal bisections appear on
the right. Neither the vectors nor their sums need to have unit length. -/
theorem component (bk : NonnegBK T J) (x z y w : V) :
    4 * |T x z y w| ≤
      bisec T J x y + bisec T J z y + bisec T J x w + bisec T J z w := by
  have hp := h.one_slot bk x (J z) (y + J w)
  have hm := h.one_slot bk x (J z) (y - J w)
  have eq := h.polarization x (J z) y (J w)
  rw [h.square z, h.square w, h.neg₂ x z y, h.neg₄, neg_neg] at eq
  have aux (v : V) : bisec T J v (y+J w) + bisec T J v (y-J w) =
      2 * (bisec T J v y + bisec T J v w) := by
    rw [h.b_symm v (y+J w), h.b_symm v (y-J w), h.b_add, h.b_sub,
      h.b_J, h.b_symm y v, h.b_symm w v]
    ring
  have t := aux (J z)
  rw [h.b_J z y, h.b_J z w] at t
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 4), ← abs_mul, ← eq]
  rw [h.square z] at hp hm
  refine (abs_sub _ _).trans ?_
  linarith [aux x]

end KahlerIdentities
end
end AncientKRF
