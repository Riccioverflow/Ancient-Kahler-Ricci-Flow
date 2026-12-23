import KRFExperiment.Algebra
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt

/-!
# Real traces and the norm bound
Both e and J ∘ e are real orthonormal frames in the geometric application.
The proof uses only equality of the ordinary and mixed sectional traces.
-/

namespace AncientKRF
noncomputable section
open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
variable {ι : Type*} [Fintype ι]

def mixedTrace (T : V → V → V → V → ℝ) (e f : ι → V) : ℝ :=
  ∑ i, ∑ j, T (e i) (f j) (e i) (f j)

def frameNormSq (T : V → V → V → V → ℝ) (e : ι → V) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, (T (e i) (e j) (e k) (e l))^2

theorem trace_bisections (h : KahlerIdentities T J) (e : ι → V) {R : ℝ}
    (tr : mixedTrace T e e = R) (mix : mixedTrace T e (J ∘ e) = R) :
    ∑ i, ∑ j, bisec T J (e i) (e j) = 2 * R := by
  simp_rw [h.b_sectional]
  simp only [sum_add_distrib]
  exact (congrArg₂ (· + ·) tr mix).trans (two_mul R).symm

theorem scalar_nonneg (bk : NonnegBK T J) (e : ι → V) {R : ℝ}
    (traceEq : ∑ i, ∑ j, bisec T J (e i) (e j) = 2 * R) : 0 ≤ R := by
  have := sum_nonneg (s := univ) (fun i _ =>
    sum_nonneg (s := univ) (fun j _ => bk (e i) (e j)))
  linarith

theorem real_component_bound (h : KahlerIdentities T J) (bk : NonnegBK T J)
    (e : ι → V) {R : ℝ} (traceEq : ∑ i, ∑ j, bisec T J (e i) (e j) = 2*R)
    (i j k l : ι) : |T (e i) (e j) (e k) (e l)| ≤ 2*R := by
  have b (i j : ι) : bisec T J (e i) (e j) ≤ 2*R := by
    rw [← traceEq]
    calc
      _ ≤ ∑ l, bisec T J (e i) (e l) :=
        single_le_sum (f := fun l => bisec T J (e i) (e l))
          (fun l _ => bk _ _) (mem_univ j)
      _ ≤ _ := single_le_sum (f := fun k => ∑ l, bisec T J (e k) (e l))
          (fun k _ => sum_nonneg (fun l _ => bk _ _)) (mem_univ i)
  linarith [h.component bk (e i) (e j) (e k) (e l), b i k, b j k, b i l, b j l]

theorem bound_of_squared {r R n : ℝ} (hR : 0 ≤ R)
    (sq : r ≤ n^4 * (2*R)^2) : Real.sqrt r ≤ (2*n^2)*R := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, sq.trans (le_of_eq (by ring))⟩

/-- Finite frame statement. The geometric theorem identifies the norm
using the upstream Riemannian metric and supplies both trace identities. -/
theorem frame_pinching (h : KahlerIdentities T J) (bk : NonnegBK T J)
    (e : ι → V) {R : ℝ} (tr : mixedTrace T e e = R)
    (mix : mixedTrace T e (J ∘ e) = R) :
    Real.sqrt (frameNormSq T e) ≤ (2*(Fintype.card ι : ℝ)^2)*R := by
  have b := trace_bisections h e tr mix
  apply bound_of_squared (scalar_nonneg bk e b)
  unfold frameNormSq
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, ∑ _k : ι, ∑ _l : ι, (2*R)^2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
        sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
      exact sq_le_sq' (abs_le.mp (real_component_bound h bk e b i j k l)).1
        (abs_le.mp (real_component_bound h bk e b i j k l)).2
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      ring

end
end AncientKRF
