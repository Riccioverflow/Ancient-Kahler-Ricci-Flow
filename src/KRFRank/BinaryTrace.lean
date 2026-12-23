import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Trace from the multiplicity of zero for a two-point spectrum -/
noncomputable section
namespace AncientKRF.Soliton

theorem even_complex_dim {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (hs : ∀ v, A (A v) = -v) :
    Even (Module.finrank ℝ E) := by
  by_contra hn
  have ho := Nat.not_even_iff_odd.mp hn
  have h : A.comp A = (-1:ℝ) • (1 : E →ₗ[ℝ] E) := by
    ext v
    simp [hs]
  have he := congrArg LinearMap.det h
  rw [LinearMap.det_comp,LinearMap.det_smul,map_one,mul_one,ho.neg_one_pow] at he
  nlinarith [sq_nonneg (LinearMap.det A)]

theorem binary_trace {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (e : Module.Basis (Fin n) ℝ V) (L : V →ₗ[ℝ] V) (W : Submodule ℝ V)
    (hW : ∀ v, v ∈ W ↔ L v = 0) {a : ℝ} (ha : a ≠ 0) (d : Fin n → ℝ)
    (hd : ∀ i, L (e i) = d i • e i) (hw : ∀ i, d i = 0 ∨ d i = a) :
    ∑ i, d i = ((n : ℝ) - Module.finrank ℝ W) * a := by
  let P := LinearMap.id - a⁻¹ • L
  have hP (i) : P (e i) = (1 - a⁻¹ * d i) • e i := by
    change e i - a⁻¹ • L (e i) = _
    rw [hd,smul_smul,sub_smul,one_smul]
  have hproj : LinearMap.IsProj W P := by
    constructor
    · intro v
      rw [← e.sum_repr v,map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul,hP i]
      apply Submodule.smul_mem
      rcases hw i with hi | hi
      · apply Submodule.smul_mem
        rw [hW,hd,hi,zero_smul]
      rw [hi,inv_mul_cancel₀ ha,sub_self,zero_smul]
      exact Submodule.zero_mem _
    intro v hv
    change v - a⁻¹ • L v = v
    rw [(hW v).mp hv,smul_zero,sub_zero]
  have ht := hproj.trace
  rw [LinearMap.trace_eq_matrix_trace ℝ e,Matrix.trace] at ht
  have hdiag (i) : (LinearMap.toMatrix e e P).diag i = 1 - a⁻¹ * d i := by
    change (LinearMap.toMatrix e e P) i i = _
    rw [LinearMap.toMatrix_apply,hP i]
    simp
  simp only [hdiag,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at ht
  rw [← ht,sub_sub_cancel,mul_comm _ a,← mul_assoc,mul_inv_cancel₀ ha,one_mul]

end AncientKRF.Soliton
end
