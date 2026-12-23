import KRFRank.BlockFormTrace
import KRFRank.BisectionPencil

/-! # The second variation controls the anti-linear part of the mixed Jacobi form -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 1400000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

variable {ι : Type*} [Fintype ι] (e : ι → V)
include h hom

theorem anti_trace (u v : V) (P : V → V →ₗ[ℝ] ℝ)
    (hs : ∀ a b, P a b = P b a)
    (hp : ∀ a b, 0 ≤ bisec T J v a + bisec T J u b - 2 * antiPart T J u v a b + P a a + P b b) :
    0 ≤ ∑ i, ∑ j, ((linePart T J u u (e i) (e j) + P (e i) (e j)) *
      (linePart T J v v (e i) (e j) + P (e i) (e j)) - antiPart T J u v (e i) (e j)^2) := by
  let A := fun z => h.bisectionRow hom u z + P z
  let B := fun z => h.bisectionRow hom v z + P z
  let C := h.antiRow hom u v
  have ha (a b) : A a b = A b a := by simp only [A,LinearMap.add_apply,
    h.bisectionRow_symm hom u a b,hs a b]
  have hb (a b) : B a b = B b a := by simp only [B,LinearMap.add_apply,
    h.bisectionRow_symm hom v a b,hs a b]
  have hc (a b) : C a b = C b a := h.anti_symm u v a b
  have he (a b) : 0 ≤ A a a + B b b - 2 * C a b := by
    change 0 ≤ bisec T J u a + P a a + (bisec T J v b + P b b) - 2 * antiPart T J u v a b
    rw [h.anti_symm u v a b]
    linarith only [hp b a]
  simp only [h.line_diag hom]
  exact block_form_trace e A B C ha hb hc he

theorem null_trace (u v : V) (hb : NonnegBK T J) (hn : bisec T J u v = 0) :
    0 ≤ ∑ i, ∑ j, (linePart T J u u (e i) (e j) * linePart T J v v (e i) (e j) -
      antiPart T J u v (e i) (e j)^2) := by
  have hp (a b) : 0 ≤ bisec T J v a + bisec T J u b - 2 * antiPart T J u v a b := by
    have he := add_nonneg (h.null_vertical hom hb hn a b) (h.null_vertical hom hb hn (J a) (-J b))
    rw [h.vertical_average] at he
    linarith only [he]
  simpa using h.anti_trace hom e u v (fun _ => 0) (fun _ _ => rfl)
    (fun a b => by simpa using hp a b)

end AncientKRF.KahlerIdentities
end
