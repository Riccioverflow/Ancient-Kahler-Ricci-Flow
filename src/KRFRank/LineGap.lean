import KRFRank.LineReaction

/-! # Equality of a row contraction and the norm of the bisectional form -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 1400000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

open TwoPlanes

include h hom

theorem line_square_gap {ι : Type*} [Fintype ι] (e : Module.Basis ι ℝ V)
    (u v : V) :
    lineReaction T J e u v ≤ ∑ i, (h.bisectionRow hom u v (e i))^2 ∧
    (lineReaction T J e u v = ∑ i, (h.bisectionRow hom u v (e i))^2 →
      ∀ w, T u v u w = T u (J v) u (J w)) := by
  let A := h.sectionRow hom u v
  let B := (h.sectionRow hom u (J v)).comp J
  let r (i : ι) := (A (e i) - B (e i))^2/2
  have hn (i : ι) : 0 ≤ r i := div_nonneg (sq_nonneg _) (by norm_num)
  have he : lineReaction T J e u v = (∑ i, (h.bisectionRow hom u v (e i))^2) - ∑ i, r i := by
    rw [← Finset.sum_sub_distrib]
    rfl
  rw [he]
  refine ⟨sub_le_self _ (Finset.sum_nonneg fun i _ => hn i),?_⟩
  intro heq
  have h₀ : ∑ i, r i = 0 := by linarith only [heq]
  have hh : A = B := by
    apply e.ext
    intro i
    have h₁ : r i = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp h₀ i
      (Finset.mem_univ i)
    unfold r at h₁
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [h₁]))
  intro w
  exact DFunLike.congr_fun hh w


end AncientKRF.KahlerIdentities
end
