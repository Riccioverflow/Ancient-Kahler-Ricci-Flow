import KRFSplitting.Moving

/-! # Recovering a strong fiber derivative from weak derivatives. -/
noncomputable section
open scoped RealInnerProductSpace
namespace AncientKRF.Moving
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem diff_pairings {f : ℝ → V} {t : ℝ}
    (h : ∀ w, DifferentiableAt ℝ (fun s => ⟪f s, w⟫) t) : DifferentiableAt ℝ f t := by
  let e := stdOrthonormalBasis ℝ V
  have eq : f = fun s => ∑ i, ⟪f s, e i⟫ • e i := by
    funext s
    simpa only [real_inner_comm (f s)] using (e.sum_repr' (f s)).symm
  rw [eq]
  exact DifferentiableAt.fun_sum fun i _ => (h (e i)).smul_const (e i)

theorem operator_deriv {A : ℝ → V →L[ℝ] V} (L : V →L[ℝ] V) {C : V → V → ℝ}
    {t : ℝ} (h : ∀ v w, HasDerivAt (fun s => ⟪A s v, w⟫) (⟪L v,w⟫ + C v w) t) :
    ∃ B : V →L[ℝ] V, HasDerivAt A (L + B) t ∧ ∀ v w, ⟪B v,w⟫ = C v w := by
  have hd := (diff_apply (A := A) fun v => diff_pairings
    fun w => (h v w).differentiableAt).hasDerivAt
  refine ⟨deriv A t - L, (by rw [add_sub_cancel]; exact hd), ?_⟩
  intro v w
  have hv := hd.clm_apply (hasDerivAt_const t v)
  simp only [map_zero, add_zero] at hv
  have hpair := (hasDerivAt_const t (innerSL ℝ w)).clm_apply hv
  simp only [zero_apply, zero_add, innerSL_apply_apply, real_inner_comm _ w] at hpair
  rw [sub_apply, inner_sub_left, hpair.unique (h v w)]
  ring

end AncientKRF.Moving
