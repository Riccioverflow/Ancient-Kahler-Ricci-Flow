import KRFExperiment.Algebra
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Null directions under nonnegative holomorphic bisectional curvature

All statements are for real vectors and use the paper's sign convention.
The first polarization is quantitative. A second polarization then identifies
null directions of the bisectional trace with the full curvature nullity.
-/
noncomputable section
namespace AncientKRF.KahlerIdentities
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

include h hom

theorem smul_second (a : ℝ) (x y z w : V) :
    T x (a • y) z w = a * T x y z w := by
  rw [h.skew, hom, h.skew y x]
  ring

theorem bisec_smul (a : ℝ) (x y : V) :
    bisec T J (a • x) y = a^2 * bisec T J x y := by
  unfold bisec
  rw [map_smul, hom, h.smul_second hom]
  ring

theorem bisec_cauchy (bk : NonnegBK T J) (x z y : V) :
    (T x (J z) y (J y))^2 ≤ bisec T J x y * bisec T J z y := by
  have q (a : ℝ) : 0 ≤ bisec T J x y * (a * a) +
      2 * T x (J z) y (J y) * a + bisec T J z y := by
    have p := bk (a • x + z) y
    rw [h.b_add, h.bisec_smul hom, hom] at p
    linarith only [p]
  have hd := discrim_le_zero q
  unfold discrim at hd
  linarith only [hd]

theorem bisec_null (bk : NonnegBK T J) {x y : V}
    (hn : bisec T J x y = 0) (z : V) : T x (J z) y (J y) = 0 := by
  have a := h.bisec_cauchy hom bk x z y
  rw [hn, zero_mul] at a
  exact sq_eq_zero_iff.mp (le_antisymm a (sq_nonneg _))

theorem null_of_basis {ι : Type*} (e : Module.Basis ι ℝ V)
    (bk : NonnegBK T J) {x : V} (hn : ∀ i, bisec T J x (e i) = 0) (y : V) :
    bisec T J x y = 0 := by
  rw [h.b_symm]
  let L : V →ₗ[ℝ] ℝ := {
    toFun := fun w => T w (J y) x (J x)
    map_add' := fun a b => h.add a b _ _ _
    map_smul' := fun a b => hom a b _ _ _ }
  have hl : L = 0 := by
    apply e.ext
    intro i
    have m := hn i
    rw [h.b_symm] at m
    exact h.bisec_null hom bk m y
  change L y = 0
  rw [hl]
  rfl

theorem null_curvature (bk : NonnegBK T J) {x : V}
    (hn : ∀ y, bisec T J x y = 0) (z y w : V) : T x z y w = 0 := by
  have p := h.polarization x (J z) y (J w)
  rw [h.bisec_null hom bk (hn _) _, h.bisec_null hom bk (hn _) _,
    h.square, h.square, h.neg₂, h.neg₄] at p
  linarith only [p]

end AncientKRF.KahlerIdentities
