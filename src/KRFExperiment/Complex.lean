import KRFExperiment.Trace
import Mathlib.Basic.Complex.Basic

/-!
# The (1,0) convention of Definition 3.1

Represent x + i y by (x,y) in two copies of a real vector space. The
eigenvectors for +i of the complexification of J are exactly x - i Jx.
The four vectors in the paper are in the order Z, W̄, Z̄, W.
-/
namespace AncientKRF
noncomputable section
open Complex

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def starVec (u : V × V) : V × V := (u.1,-u.2)
def holVec (J : V →ₗ[ℝ] V) (x : V) : V × V := (x, -J x)
def IsHol (J : V →ₗ[ℝ] V) (u : V × V) : Prop :=
  (J u.1, J u.2) = (-u.2, u.1)

theorem holVec_isHol (J : V →ₗ[ℝ] V) (sq : ∀ x, J (J x) = -x) (x : V) :
    IsHol J (holVec J x) := by simp [IsHol, holVec, sq]

theorem IsHol.expand {J : V →ₗ[ℝ] V} {u : V × V} (hu : IsHol J u) :
    holVec J u.1 = u := by
  have hu' : J u.1 = -u.2 := congrArg Prod.fst hu
  simp [holVec, hu']

/-- Evaluation of a four-tensor after extending the first pair of slots. -/
def extendPair (T : V → V → V → V → ℝ) (u v : V × V) (x y : V) : ℂ :=
  (T u.1 v.1 x y : ℂ) - T u.2 v.2 x y +
    I * ((T u.1 v.2 x y : ℂ) + T u.2 v.1 x y)

/-- Expansion by complex multilinearity in all four slots. -/
def extendCurvature (T : V → V → V → V → ℝ) (u v w z : V × V) : ℂ :=
  extendPair T u v w.1 z.1 - extendPair T u v w.2 z.2 +
    I * (extendPair T u v w.1 z.2 + extendPair T u v w.2 z.1)

/-- Requiring a nonnegative real value also forces the imaginary part to vanish. -/
def ComplexBK (T : V → V → V → V → ℝ) (J : V →ₗ[ℝ] V) : Prop :=
  ∀ u v, IsHol J u → IsHol J v → ∃ r : ℝ, 0 ≤ r ∧
    extendCurvature T u (starVec v) (starVec u) v = r

variable {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}

theorem complex_bisection (h : KahlerIdentities T J) (x y : V) :
    extendCurvature T (holVec J x) (starVec (holVec J y))
      (starVec (holVec J x)) (holVec J y) = (4 : ℂ) * (bisec T J x y : ℂ) := by
  rw [h.b_sectional]
  have symm : T x (J y) x y = T x y x (J y) := h.pair _ _ _ _
  simp only [extendCurvature, extendPair, holVec, starVec, neg_neg,
    h.neg₁, h.neg₄, h.invariant, h.last_invariant,
    h.moveJ, h.moveJ_last, symm, Complex.ofReal_neg, Complex.ofReal_add]
  apply Complex.ext <;> simp <;> ring

theorem complexBK_iff (h : KahlerIdentities T J) : ComplexBK T J ↔ NonnegBK T J := by
  constructor
  · intro bk x y
    obtain ⟨r,hr,eq⟩ := bk _ _ (holVec_isHol J h.square x) (holVec_isHol J h.square y)
    rw [complex_bisection h] at eq
    have t := congrArg Complex.re eq
    simp at t
    linarith
  · intro bk u v hu hv
    rw [← hu.expand, ← hv.expand]
    exact ⟨4 * bisec T J u.1 v.1, mul_nonneg (by norm_num) (bk _ _),
      by rw [complex_bisection h]; push_cast; rfl⟩

end
end AncientKRF
