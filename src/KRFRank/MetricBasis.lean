import KRFRank.DiagonalSign
import Mathlib.Tactic.FieldSimp

/-! # Normalizing a basis without changing the ambient norm -/
noncomputable section
namespace AncientKRF.Soliton
open Module
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {e : Basis (Fin (finrank ℝ V)) ℝ V}

theorem metric_basis (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ v w, B v w = B w v)
    (hp : ∀ v : V, v ≠ 0 → 0 < B v v) :
    ∃ d : Fin (finrank ℝ V) → V, ∀ i j, B (d i) (d j) = if i = j then 1 else 0 := by
  let := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  obtain ⟨d,hd⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) ⟨hs⟩
  refine ⟨fun i => (Real.sqrt (B (d i) (d i)))⁻¹ • d i,fun i j => ?_⟩
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  split
  · next h =>
      subst j
      have hi := hp (d i) (d.ne_zero i)
      have ht := Real.sqrt_pos.mpr hi
      field_simp
      exact (Real.sq_sqrt hi.le).symm
  next h =>
    rw [show B (d i) (d j) = 0 from hd h,mul_zero,mul_zero]

end AncientKRF.Soliton
end
