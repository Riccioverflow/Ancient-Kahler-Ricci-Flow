import KRFRank.SphericalRadius

/-! # Testing a complex linear immersion from the plane along one nonzero vector -/
noncomputable section
open scoped ContDiff
namespace AncientKRF.TwoPlanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem expand_complex {v : ℂ} (hv : v ≠ 0) (w : ℂ) :
    ∃ a b : ℝ, w = a • v + b • (Complex.I * v) := by
  refine ⟨(w / v).re, (w / v).im, ?_⟩
  have he := congrArg (fun z : ℂ => z * v) (Complex.re_add_im (w / v))
  simpa only [Complex.real_smul,add_mul,mul_assoc,div_mul_cancel₀ _ hv] using he.symm

theorem complex_direction (A : ℂ →L[ℝ] E) (L : E →ₗ[ℝ] E) (hsq : ∀ x, L (L x) = -x)
    {z : ℂ} (hne : A z ≠ 0) (hi : A (Complex.I * z) = L (A z)) :
    (∀ w, A (Complex.I * w) = L (A w)) ∧ Function.Injective A := by
  have hz : z ≠ 0 := by rintro rfl; simp at hne
  have hall (w : ℂ) : A (Complex.I * w) = L (A w) := by
    obtain ⟨a,b,rfl⟩ := expand_complex hz w
    rw [mul_add,mul_smul_comm,mul_smul_comm,← mul_assoc Complex.I Complex.I,Complex.I_mul_I,
      neg_one_mul,map_add,map_add,map_smul,map_smul,map_smul,map_smul,map_neg,hi,
      map_add,map_smul,map_smul,hsq]
  refine ⟨hall,fun u v huv => sub_eq_zero.mp ?_⟩
  have he : A (u-v) = 0 := by rw [map_sub,huv,sub_self]
  by_contra h
  obtain ⟨a,b,hz'⟩ := expand_complex h z
  apply hne
  rw [hz',map_add,map_smul,map_smul,hall,he,map_zero,smul_zero,smul_zero,add_zero]

end AncientKRF.TwoPlanes
end
