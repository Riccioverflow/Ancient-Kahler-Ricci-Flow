import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Trace positivity for two Hermitian forms nonnegative on one another's ranges -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

private theorem cancel_positive {z p : ℂ} (hp : 0 ≤ p) (hn : p ≠ 0) (h : 0 ≤ z * p) :
    0 ≤ z := by
  obtain ⟨hp,hi⟩ := Complex.nonneg_iff.mp hp
  have hp' : 0 < p.re := hp.lt_of_ne (fun he => hn (Complex.ext he.symm hi.symm))
  rw [Complex.nonneg_iff,Complex.mul_re,Complex.mul_im,← hi,mul_zero,sub_zero,mul_zero,zero_add] at h
  exact Complex.nonneg_iff.mpr ⟨nonneg_of_mul_nonneg_left h.1 hp',
    ((mul_eq_zero.mp h.2.symm).resolve_right hp'.ne').symm⟩

variable {A B : Matrix ι ι ℂ}

theorem sandwich (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : ∀ v, 0 ≤ star (A *ᵥ v) ⬝ᵥ (B *ᵥ (A *ᵥ v))) :
    (A * B * A).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold Matrix.IsHermitian
    rw [conjTranspose_mul,conjTranspose_mul,ha.eq,hb.eq,mul_assoc]
  intro v
  have hv := h v
  rw [star_mulVec,ha.eq,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec] at hv
  exact hv

theorem trace_nonneg_on_ranges (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hab : ∀ v, 0 ≤ star (A *ᵥ v) ⬝ᵥ (B *ᵥ (A *ᵥ v)))
    (hba : ∀ v, 0 ≤ star (B *ᵥ v) ⬝ᵥ (A *ᵥ (B *ᵥ v))) :
    0 ≤ (A * B).trace := by
  classical
  rw [Matrix.trace_eq_sum_roots_charpoly]
  apply Multiset.sum_nonneg
  intro z hz
  by_cases he : z = 0
  · exact le_of_eq he.symm
  have hr := (Polynomial.mem_roots (Matrix.charpoly_monic (A * B)).ne_zero).mp hz
  rw [← Matrix.charpoly_toLin',← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hr
  obtain ⟨x,hx,hne⟩ := hr.exists_hasEigenvector
  have hx' : (A * B) *ᵥ x = z • x := Module.End.mem_eigenspace_iff.mp hx
  let u := z⁻¹ • (B *ᵥ x)
  have hu : A *ᵥ u = x := by
    unfold u
    rw [mulVec_smul,mulVec_mulVec,hx',inv_smul_smul₀ he]
  have hp := hab u
  rw [hu] at hp
  apply cancel_positive hp
  · intro hzero
    have hw := (sandwich ha hb hab).dotProduct_mulVec_zero_iff (x := u)
    rw [← mulVec_mulVec,hu,hx'] at hw
    have hh : star u ⬝ᵥ (z • x) = 0 := by
      rw [← hx',← mulVec_mulVec,dotProduct_mulVec,← ha.eq,← star_mulVec,hu]
      exact hzero
    exact (smul_ne_zero he hne) (hw.mp hh)
  · have hq := hba x
    rw [mulVec_mulVec,hx',star_mulVec,hb.eq,← dotProduct_mulVec,mulVec_smul,
      dotProduct_smul,smul_eq_mul] at hq
    exact hq

end AncientKRF.Paper.Isotropic
end
