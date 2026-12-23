import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Uniqueness on a fixed invariant subspace for a family of covectors -/
noncomputable section
open Set
namespace AncientKRF.Factor

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem covector_deriv (u : ℝ → V →L[ℝ] ℝ) (v : V →L[ℝ] ℝ)
    (s : Set ℝ) (t : ℝ)
    (h : ∀ x, HasDerivWithinAt (fun r => u r x) (v x) s t) :
    HasDerivWithinAt u v s t := by
  let b := Module.finBasis ℝ V
  let c := fun i => (b.coord i).toContinuousLinearMap
  have rep (p : V →L[ℝ] ℝ) : ∑ i, p (b i) • c i = p := by
    ext x
    rw [sum_apply]
    change ∑ i, p (b i) * (b.repr x i) = p x
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using congrArg p (b.sum_repr x)
  have d : HasDerivWithinAt (fun r => ∑ i, u r (b i) • c i)
      (∑ i, v (b i) • c i) s t :=
    HasDerivWithinAt.fun_sum fun i _ => (h (b i)).smul_const _
  simpa only [rep] using d

theorem covector_zero (S : Submodule ℝ V) (u : ℝ → V →L[ℝ] ℝ)
    (A : ℝ → V →L[ℝ] V) (hA : ContinuousOn A (Ici 0))
    (hS : ∀ t ≥ 0, ∀ v ∈ S, A t v ∈ S)
    (hd : ∀ t ≥ 0, ∀ v, HasDerivWithinAt (fun r => u r v) (u t (A t v)) (Ici 0) t)
    (h0 : ∀ v ∈ S, u 0 v = 0) (t : ℝ) (ht : 0 ≤ t) :
    ∀ v ∈ S, u t v = 0 := by
  let f (s : ℝ) := (u s).comp S.subtypeL
  let d (s : ℝ) := ((u s).comp (A s)).comp S.subtypeL
  have hs (s : ℝ) (hr : 0 ≤ s) : HasDerivWithinAt f (d s) (Ici 0) s :=
    covector_deriv f (d s) _ _ (fun v => hd s hr v)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.mono (show Icc 0 t ⊆ Ici 0 from fun _ h => h.1))
  have hb (s : ℝ) (hr : s ∈ Ico 0 t) : ‖d s‖ ≤ K * ‖f s‖ := by
    rw [mul_comm]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _)
      ((norm_nonneg _).trans (hK s ⟨hr.1,hr.2.le⟩)))
    intro v
    let w : S := ⟨A s v,hS s hr.1 v v.property⟩
    calc ‖d s v‖ = ‖f s w‖ := rfl
      _ ≤ ‖f s‖ * ‖w‖ := (f s).le_opNorm w
      _ ≤ ‖f s‖ * (K * ‖v‖) := mul_le_mul_of_nonneg_left
        (((A s).le_opNorm v).trans (mul_le_mul_of_nonneg_right
          (hK s ⟨hr.1,hr.2.le⟩) (norm_nonneg _))) (norm_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  have hz : f t = 0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun s h => (hs s h.1).continuousWithinAt.mono (fun _ m => m.1))
    (fun s h => (hs s h.1).mono (Ici_subset_Ici.mpr h.1))
    (ContinuousLinearMap.ext fun v => h0 v v.property) hb t ⟨ht,le_rfl⟩
  exact fun v hv => DFunLike.congr_fun hz (⟨v,hv⟩ : S)

end AncientKRF.Factor
end
